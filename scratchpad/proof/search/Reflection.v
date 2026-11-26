(* Each boolean of Checks.v that the search reads for a Prop is that Prop:
   [b ... = true <-> P ...], so the build fails where the two drift apart
   and a statement the search checks is the statement as written.

   [same] decides equality at every type, as the search's comparison of
   bytes does. Where a boolean ranges over a finite list in place of
   every name, fact, value or hole, the lemma proves the rest read
   alike, or read nothing. [clash_free_b] and [quiet_b] need the laws
   of the language, which every statement assumes. *)
From Stdlib Require Import List Bool PeanoNat Permutation Setoid Lia.
From Proof Require Import Engine EngineStatements EngineLayer1 fixpoint.Information fixpoint.lemmas.General
  fixpoint.lemmas.Foundations fixpoint.lemmas.Assembly fixpoint.lemmas.Covering fixpoint.lemmas.Classes search.Checks.
Import ListNotations.

(* ------------------------------------------------------------ equality of the engine's names *)

Ltac word_eqb := intros [] []; cbn; rewrite ?Nat.eqb_eq; split; congruence.
Lemma block_eqb_eq : forall a b, block_eqb a b = true <-> a = b. Proof. word_eqb. Qed.
Lemma fact_eqb_eq : forall a b, fact_eqb a b = true <-> a = b. Proof. word_eqb. Qed.
Lemma action_eqb_eq : forall a b, action_eqb a b = true <-> a = b. Proof. word_eqb. Qed.
Lemma head_eqb_eq : forall a b, head_eqb a b = true <-> a = b. Proof. word_eqb. Qed.
Lemma description_eqb_eq : forall a b, description_eqb a b = true <-> a = b.
Proof. intros [] []; cbn; rewrite ?Nat.eqb_eq; split; congruence. Qed.
Lemma hole_eqb_eq a b : hole_eqb a b = true <-> a = b.
Proof.
  revert b; induction a as [b d|x IH h i]; intros [b' d'|y h' j]; cbn; try (split; congruence).
  - rewrite andb_true_iff, block_eqb_eq, description_eqb_eq. split; [intros [-> ->]|intros E; injection E]; auto.
  - rewrite !andb_true_iff, IH, head_eqb_eq, Nat.eqb_eq. split; [intros [[-> ->] ->]|intros E; injection E]; auto.
Qed.
Lemma act_eqb_eq a b : act_eqb a b = true <-> a = b.
Proof.
  destruct a as [a|a a'], b as [b|b b']; cbn; rewrite ?andb_true_iff, ?action_eqb_eq, ?value_eqb_eq; split; congruence || intuition congruence.
Qed.

(* A key no entry has is not found. *)
Lemma assoc_absent {B} (l : list (fact * B)) f : ~ In f (map fst l) -> assoc fact_eqb l f = None.
Proof.
  induction l as [|[k v] l IH]; intros N; cbn; [reflexivity|].
  destruct (fact_eqb f k) eqn:E; [apply fact_eqb_eq in E; subst; exfalso; apply N; now left|].
  apply IH. intros H; apply N; now right.
Qed.

(* A list each of whose members is matched, by [r], to its own member of
   another is a reordering of it, member by member alike. *)
Lemma matched_iff {A} (r : A -> A -> bool) (R : A -> A -> Prop) a b :
  Forall (fun x => forall y, r x y = true <-> R x y) a -> matched r a b = true <-> alike_lists R a b.
Proof.
  intros F. revert b. induction F as [|x a Hx F IH]; intros b; cbn.
  - destruct b as [|y b]; split; intros H; try discriminate.
    + exists []. split; constructor.
    + reflexivity.
    + destruct H as (b' & P & F2). inversion F2; subst. exfalso. eapply Permutation_nil_cons, Permutation_sym, P.
  - rewrite existsb_exists. split.
    + intros ((i, y) & Hin & E). cbn in E. apply andb_true_iff in E as [E1 E2]. apply IH in E2 as (b'' & P & F2).
      exists (y :: b''). split; [|constructor; [now apply Hx|exact F2]].
      eapply Permutation_trans; [apply (permutation_at b i y), indexed_nth, Hin|]. now constructor.
    + intros (b' & P & F2). inversion F2 as [|? y ? b'' Rxy F2']; subst.
      assert (Hy : In y b) by (eapply Permutation_in; [apply Permutation_sym, P|now left]).
      apply In_nth_error in Hy as (i & Hi). exists (i, y). split; [now apply in_indexed|]. cbn.
      apply andb_true_iff; split; [now apply Hx|]. apply IH. exists b''. split; [|exact F2'].
      apply Permutation_cons_inv with y. eapply Permutation_trans; [apply Permutation_sym, permutation_at, Hi|exact P].
Qed.

Lemma alike_lists_eq {A} (a b : list A) : alike_lists eq a b <-> Permutation a b.
Proof.
  split.
  - intros (b' & P & F). enough (a = b') by (subst; now apply Permutation_sym). clear P.
    induction F; congruence.
  - intros P. exists a. split; [now apply Permutation_sym|]. clear P. induction a; constructor; auto.
Qed.

Lemma forall_all {A} (P : A -> Prop) l : (forall x, P x) -> Forall P l.
Proof. intros H. induction l; constructor; auto. Qed.

Lemma decided_by {A} (eqb : A -> A -> bool) : (forall a b, eqb a b = true <-> a = b) -> forall a b : A, {a = b} + {a <> b}.
Proof.
  intros H a b. destruct (eqb a b) eqn:E; [left; now apply H|right; intros F; apply H in F; congruence].
Qed.
Definition value_dec := decided_by value_eqb value_eqb_eq.
Definition hole_dec := decided_by hole_eqb hole_eqb_eq.
Definition action_dec := decided_by action_eqb action_eqb_eq.
Definition fact_dec := decided_by fact_eqb fact_eqb_eq.

Lemma option_rel_eq {A} (a b : option A) : option_rel eq a b <-> a = b.
Proof. destruct a, b; cbn; split; congruence || easy. Qed.

(* A check of each member but those [p] excuses. *)
Lemma forallb_unless {A} (p q : A -> bool) (Q : A -> Prop) l :
  (forall x, q x = true <-> Q x) -> forallb (fun x => p x || q x) l = true <-> forall x, In x l -> p x = false -> Q x.
Proof.
  intros H. rewrite forallb_forall. split; intros K x Hx.
  - intros P. apply H. specialize (K x Hx). now rewrite P in K.
  - destruct (p x) eqn:P; [reflexivity|]. apply H, K; auto.
Qed.

Lemma same_values_iff a b : same_values a b = true <-> forall w, In w a <-> In w b.
Proof.
  unfold same_values. rewrite andb_true_iff, !forallb_forall. setoid_rewrite existsb_exists.
  split.
  - intros [H1 H2] w. split; intros Hw; [destruct (H1 w Hw) as (u & Hu & E)|destruct (H2 w Hw) as (u & Hu & E)];
      apply value_eqb_eq in E; now subst.
  - intros H. split; intros w Hw; exists w; (split; [now apply H|apply value_eqb_refl]).
Qed.

(* ------------------------------------------------------------ what a store does not name *)

(* A value no equation names is its own class. *)
Lemma class_in_unnamed l v : (forall e, In e l -> one e <> v /\ other e <> v) -> class_in l v = [v].
Proof.
  intros H. unfold class_in. cbn [equal_through length map].
  replace (flat_map _ _) with (@nil value); [reflexivity|].
  induction l as [|e l IH]; [reflexivity|]. cbn [map flat_map].
  destruct (H e (or_introl eq_refl)) as [N1 N2]. cbn [existsb].
  rewrite (value_eqb_false _ _ N1), (value_eqb_false _ _ N2). cbn. apply IH. intros e' He'. apply H. now right.
Qed.

Lemma unnamed_of_values (l : list equality) v :
  ~ In v (flat_map (fun e => [one e; other e]) l) -> forall e, In e l -> one e <> v /\ other e <> v.
Proof.
  intros N e He. split; intros E; apply N, in_flat_map; exists e; split; [exact He|left; exact E|exact He|right; left; exact E].
Qed.

Lemma sources_unnamed L s g v :
  (forall e, In e (store_at s g) -> one e <> v /\ other e <> v) -> subject_sources L s g (OfValue v) = [].
Proof.
  unfold subject_sources, class_of. generalize (store_at s g) as l. intros l H. rewrite (class_in_unnamed _ _ H).
  induction l as [|e l IH]; [reflexivity|]. cbn [filter existsb].
  rewrite (value_eqb_false _ _ (proj1 (H e (or_introl eq_refl)))). apply IH. intros e' He'. apply H. now right.
Qed.

(* ------------------------------------------------------------ names of no group *)

(* A name of no group but [] is the head of its chain, which goes on as
   the chain of every other such name. *)
Definition rest_of_none (s : state) : list (list nat) :=
  match length (groups s) with 0 => [] | S n => climb n s [] end.

Lemma chain_unnamed s g : find_group s g = None -> g <> [] -> chain s g = g :: rest_of_none s.
Proof.
  intros F N. unfold chain, rest_of_none. destruct (length (groups s)) as [|n]; [reflexivity|]. cbn [climb].
  unfold up_of at 1. rewrite F. destruct (same_path [] g) eqn:E; [apply same_path_eq in E; congruence|].
  unfold up_of. now rewrite F.
Qed.

Lemma name_of_none_unnamed s : find_group s (name_of_none s) = None.
Proof.
  unfold find_group. destruct (find _ _) as [h|] eqn:F; [|reflexivity]. exfalso.
  apply find_some in F as [Hh E]. apply same_path_eq in E.
  pose proof (proj1 (list_max_le (map (@length nat) (map gid (groups s))) _) (le_n _)) as M.
  rewrite Forall_forall in M. specialize (M (length (gid h)) (in_map _ _ _ (in_map _ _ _ Hh))).
  rewrite E in M. unfold name_of_none in M. rewrite repeat_length in M. lia.
Qed.

Lemma name_of_none_nonempty s : name_of_none s <> [].
Proof. discriminate. Qed.

(* A statement of every name holds where it holds of the names read,
   when each name of no group reads what [name_of_none] reads. *)
Lemma names_read_cover s (P : list nat -> Prop) :
  (forall g, find_group s g = None -> g <> [] -> P (name_of_none s) -> P g) ->
  (forall g, P g) <-> (forall g, In g (names_read s) -> P g).
Proof.
  intros Inv. split; [auto|]. intros H g.
  destruct (find_group s g) as [h|] eqn:F.
  - apply H. right; right. unfold find_group in F. apply find_some in F as [Hh E]. apply same_path_eq in E.
    subst g. now apply in_map.
  - destruct g as [|n g]; [apply H; now left|]. apply Inv; [exact F|discriminate|]. apply H. right; now left.
Qed.

(* What two names of no group read: no layer of their own, then the same. *)
Lemma unnamed_alike s g : find_group s g = None -> g <> [] ->
  failed_at s g = failed_at s (name_of_none s) /\ store_at s g = store_at s (name_of_none s) /\
  entries_around s g = entries_around s (name_of_none s).
Proof.
  intros F N. pose proof (name_of_none_unnamed s) as F'.
  unfold failed_at, store_at, entries_around, layer_equations.
  rewrite !chain_unnamed by auto using name_of_none_nonempty. cbn [existsb flat_map]. rewrite F, F'. auto.
Qed.

Section Reflection.
Variable L : language.
Variable same : forall {A : Type}, A -> A -> bool.
(* [same] is equality, as the same bytes are. *)
Hypothesis same_spec : forall (A : Type) (x y : A), same x y = true <-> x = y.
Lemma same_true {A} (x y : A) : same x y = true -> x = y. Proof. apply same_spec. Qed.
Lemma same_refl {A} (x : A) : same x x = true. Proof. now apply same_spec. Qed.

Lemma member_iff {A} (x : A) l : member (@same) x l = true <-> In x l.
Proof.
  unfold member. rewrite existsb_exists. split.
  - intros (y & H & E). apply same_true in E. now subst.
  - intros H. exists x. split; [exact H|apply same_refl].
Qed.

Lemma same_list_iff {A} (a b : list A) : same_list (@same) a b = true <-> same_set a b.
Proof.
  unfold same_list, same_set, incl. rewrite andb_true_iff, !forallb_forall.
  split; intros [H1 H2]; split; intros x Hx; apply member_iff; auto; now apply member_iff, H1 || apply member_iff, H2.
Qed.

Lemma matched_same_iff {A} (a b : list A) : matched (@same A) a b = true <-> Permutation a b.
Proof. rewrite <- alike_lists_eq. apply matched_iff, forall_all. intros x y. apply same_spec. Qed.

Lemma option_same_iff {A} (r : A -> A -> bool) (R : A -> A -> Prop) a b :
  (forall x y, r x y = true <-> R x y) -> option_same r a b = true <-> option_rel R a b.
Proof. intros H. destruct a, b; cbn; try apply H; split; easy. Qed.

(* ------------------------------------------------------------ holds_task *)

Lemma task_alike_b_iff t u : task_alike_b (@same) t u = true <-> task_alike t u.
Proof.
  unfold task_alike_b, task_alike. rewrite !andb_true_iff, !same_spec, !same_path_eq, block_eqb_eq, same_list_iff.
  tauto.
Qed.

Lemma holds_task_here_b_iff s t : holds_task_here_b L (@same) s t = true <-> holds_task_here L s t.
Proof.
  unfold holds_task_here_b, holds_task_here. cbv zeta. destruct (joined_by t) as [[a b]|].
  - rewrite existsb_exists. split.
    + intros (t' & Hin & H).
      destruct (joined_by t') as [[a' b']|] eqn:J; [|discriminate].
      apply andb_true_iff in H as [G H]. apply same_path_eq in G. now exists t', a', b'.
    + intros (t' & a' & b' & Hin & J & G & H).
      exists t'. split; [exact Hin|]. now rewrite J, G, same_path_refl.
  - rewrite existsb_exists. split; (intros (u & Hu & H); exists u; split; [exact Hu|now apply task_alike_b_iff]).
Qed.

Theorem holds_task_b_iff s t : holds_task_b L (@same) s t = true <-> holds_task L s t.
Proof.
  unfold holds_task_b, holds_task. destruct (joined_by t) as [[a b]|].
  - rewrite orb_true_iff. now rewrite holds_task_here_b_iff.
  - apply holds_task_here_b_iff.
Qed.

(* ------------------------------------------------------------ covered *)

Theorem covered_b_iff s i : covered_b L (@same) s i = true <-> covered L s i.
Proof.
  unfold covered_b, covered. cbv zeta. rewrite orb_true_iff.
  assert (F : match item_group i with Some g => failed_at s g | None => false end = true <->
              exists g, item_group i = Some g /\ failed_at s g = true).
  { destruct (item_group i) as [g|]; split; [eauto|intros (h & E & H); congruence|discriminate|intros (h & E & _); discriminate]. }
  rewrite F. apply or_iff_compat_l. clear F.
  destruct i as [g u k a|t|t|w|c|b r|g f v|g e|g x|g a|g o en|g x v|g e|g x|g e|g x|e|c]; cbv beta iota zeta;
    try apply member_iff.
  - apply holds_task_b_iff.
  - split; easy.
  - destruct (held L s g f) as [w|]; [|split; [discriminate|intros (w & E & _); discriminate]].
    destruct (join L f (holds v) (holds w)) as [u|] eqn:J.
    + rewrite value_eqb_eq. split; [intros ->; now exists w|intros (w' & E & J'); injection E as <-; congruence].
    + split; [discriminate|intros (w' & E & J'); injection E as <-; congruence].
  - destruct (by_rule e); [destruct (decided_side L e) as [[x v]|]|]; try reflexivity.
    rewrite (option_same_iff _ _ _ _ value_eqb_eq). apply option_rel_eq.
  - reflexivity.
  - destruct a; [reflexivity|split; easy].
Qed.

(* ------------------------------------------------------------ the order of a fact's values *)

Section Order.
Hypothesis laws_hold : laws L.

(* Two values below a third join, below it. *)
Lemma join_below f a b w :
  join L f a w = Some w -> join L f b w = Some w -> exists d, join L f a b = Some d /\ join L f d w = Some w.
Proof.
  destruct laws_hold as ((_ & _ & _ & _ & _ & _ & Hassoc & _) & _). intros A B.
  specialize (Hassoc f a b w). rewrite B, A in Hassoc.
  destruct (join L f a b) as [d|]; [now exists d|discriminate].
Qed.

Lemma join_above_left f a b d : join L f a b = Some d -> join L f a d = Some d.
Proof.
  destruct laws_hold as ((_ & _ & _ & _ & Hidem & _ & Hassoc & _) & _). intros J.
  specialize (Hassoc f a a b). rewrite Hidem, J in Hassoc. now rewrite <- Hassoc.
Qed.

Lemma join_above_right f a b d : join L f a b = Some d -> join L f b d = Some d.
Proof.
  destruct laws_hold as ((_ & _ & _ & _ & _ & Hcomm & _) & _). intros J. rewrite Hcomm in J.
  exact (join_above_left _ _ _ _ J).
Qed.

(* Where the values a view's layers hold of a fact have a bound, their
   join, which `view_join` reads, is defined and is one. *)
Lemma view_join_bound s g f w0 :
  (forall x v, In x (chain s g) -> assoc fact_eqb (layer_facts s x) f = Some v -> join L f (holds v) w0 = Some w0) ->
  match view_join L s g f with
  | Unheld => forall x, In x (chain s g) -> assoc fact_eqb (layer_facts s x) f = None
  | HeldAt c => join L f c w0 = Some w0 /\
                forall x v, In x (chain s g) -> assoc fact_eqb (layer_facts s x) f = Some v -> join L f (holds v) c = Some c
  | Clashed => False
  end.
Proof.
  destruct laws_hold as ((_ & _ & _ & _ & Hidem & _) & _).
  unfold view_join. generalize (chain s g) as l. induction l as [|h l IH]; intros B; cbn [fold_right].
  - intros x [].
  - specialize (IH (fun x v Hx => B x v (or_intror Hx))).
    destruct (fold_right _ Unheld l) as [|c|]; destruct (assoc fact_eqb (layer_facts s h) f) as [v|] eqn:A;
      try contradiction.
    + split; [exact (B h v (or_introl eq_refl) A)|]. intros x v' [<-|Hx] A'.
      * rewrite A in A'. injection A' as <-. apply Hidem.
      * now rewrite IH in A'.
    + intros x [<-|Hx]; auto.
    + destruct IH as [Cw IH].
      destruct (join_below f c (holds v) w0 Cw (B h v (or_introl eq_refl) A)) as (d & J & Dw). rewrite J.
      split; [exact Dw|]. intros x v' [<-|Hx] A'.
      * rewrite A in A'. injection A' as <-. exact (join_above_right _ _ _ _ J).
      * exact (below_climbs L f _ _ _ laws_hold (IH x v' Hx A') (join_above_left _ _ _ _ J)).
    + destruct IH as [Cw IH]. split; [exact Cw|]. intros x v' [<-|Hx] A'; [congruence|]. exact (IH x v' Hx A').
Qed.

End Order.

(* ------------------------------------------------------------ clash_free, quiet, one_head_each *)

Lemma assoc_key {B} (l : list (fact * B)) f v : assoc fact_eqb l f = Some v -> In f (map fst l).
Proof.
  intros A. destruct (in_dec fact_dec f (map fst l)) as [H|N]; [exact H|]. now rewrite assoc_absent in A.
Qed.

Lemma assoc_present {B} (l : list (fact * B)) f : In f (map fst l) -> exists v, assoc fact_eqb l f = Some v.
Proof.
  induction l as [|[k v] l IH]; intros H; [contradiction|]. cbn.
  destruct (fact_eqb f k) eqn:E; [now exists v|]. destruct H as [H|H]; [cbn in H; subst f; now rewrite (proj2 (fact_eqb_eq k k) eq_refl) in E|].
  now apply IH.
Qed.

(* The bound of one fact, at one name. *)
Lemma bound_at_iff s g f :
  laws L -> In f (flat_map (fun x => map fst (layer_facts s x)) (chain s g)) ->
  existsb (fun w => forallb (fun v => option_same value_eqb (join L f v w) (Some w))
                            (flat_map (fun x => match assoc fact_eqb (layer_facts s x) f with Some v => [holds v] | None => [] end) (chain s g)))
          (match view_join L s g f with
           | HeldAt w => w :: flat_map (fun x => match assoc fact_eqb (layer_facts s x) f with Some v => [holds v] | None => [] end) (chain s g)
           | _ => flat_map (fun x => match assoc fact_eqb (layer_facts s x) f with Some v => [holds v] | None => [] end) (chain s g)
           end) = true <->
  exists w, forall x v, In x (chain s g) -> assoc fact_eqb (layer_facts s x) f = Some v -> join L f (holds v) w = Some w.
Proof.
  intros Laws Hf.
  set (vs := flat_map (fun x => match assoc fact_eqb (layer_facts s x) f with Some v => [holds v] | None => [] end) (chain s g)).
  assert (Vs : forall u, In u vs <-> exists x v, In x (chain s g) /\ assoc fact_eqb (layer_facts s x) f = Some v /\ holds v = u).
  { intros u. unfold vs. rewrite in_flat_map. split.
    - intros (x & Hx & Hu). destruct (assoc _ _ _) as [v|] eqn:A; [|contradiction]. destruct Hu as [<-|[]]. now exists x, v.
    - intros (x & v & Hx & A & <-). exists x. split; [exact Hx|]. rewrite A. now left. }
  assert (Below : forall w, forallb (fun v => option_same value_eqb (join L f v w) (Some w)) vs = true <->
                            forall x v, In x (chain s g) -> assoc fact_eqb (layer_facts s x) f = Some v -> join L f (holds v) w = Some w).
  { intros w. rewrite forallb_forall. split.
    - intros H x v Hx A. apply option_rel_eq, (option_same_iff _ _ _ _ value_eqb_eq), H, Vs. now exists x, v.
    - intros H u Hu. apply Vs in Hu as (x & v & Hx & A & <-). apply (option_same_iff _ _ _ _ value_eqb_eq), option_rel_eq.
      exact (H x v Hx A). }
  rewrite existsb_exists. split.
  - intros (w & _ & H). exists w. now apply Below.
  - intros (w0 & H). pose proof (view_join_bound Laws s g f w0 H) as J.
    apply in_flat_map in Hf as (x & Hx & Hk). destruct (assoc_present _ _ Hk) as (v & A).
    destruct (view_join L s g f) as [|c|]; [now rewrite J in A|exists c|contradiction].
    split; [now left|]. apply Below, J.
Qed.

Theorem clash_free_b_iff s : laws L -> clash_free_b L s = true <-> clash_free L s.
Proof.
  intros Laws. unfold clash_free_b, clash_free. cbv zeta. rewrite forallb_forall.
  set (P := fun g => forall f, failed_at s g = false ->
                     exists w, forall x v, In x (chain s g) -> assoc fact_eqb (layer_facts s x) f = Some v ->
                                           join L f (holds v) w = Some w).
  transitivity (forall g, In g (names_read s) -> P g).
  - split; intros H g Hg; specialize (H g Hg); unfold P in *; rewrite ?orb_true_iff, ?forallb_forall in *.
    + intros f Ff. destruct H as [Fa|H]; [congruence|].
      destruct (in_dec fact_dec f (flat_map (fun x => map fst (layer_facts s x)) (chain s g))) as [Hf|N].
      * now apply (bound_at_iff s g f Laws Hf), H.
      * exists (Value 0). intros x v Hx A. exfalso. apply N, in_flat_map. exists x. split; [exact Hx|]. exact (assoc_key _ _ _ A).
    + destruct (failed_at s g) eqn:Fa; [now left|right]. intros f Hf.
      apply (bound_at_iff s g f Laws Hf), H, eq_refl.
  - transitivity (forall g, P g); [|unfold P; split; intros H g; [intros f|]; apply H].
    symmetry. apply names_read_cover. intros g F N H f Fa.
    destruct (unnamed_alike s g F N) as (Ea & _). rewrite Ea in Fa. destruct (H f Fa) as (w & B). exists w.
    intros x v Hx A. rewrite chain_unnamed in Hx by auto. destruct Hx as [<-|Hx].
    + unfold layer_facts in A. now rewrite F in A.
    + apply (B x v); [|exact A]. rewrite chain_unnamed by auto using name_of_none_unnamed, name_of_none_nonempty. now right.
Qed.

(* An entry of a view's conflicts that no read can see as a mark. *)
Lemma unmarked_entry_iff s g (y : option subject) :
  laws L ->
  match y with
  | Some (OfFact _) => false
  | Some (OfValue v) => negb (existsb (fun u => match shape_of L u with IsHole _ => true | _ => false end) (class_of s g v))
  | None => true
  end = true <->
  forall x, match y with Some y => same_subject s g (subject_of L x) y | None => false end = false.
Proof.
  intros ((Hof & _ & Hhole & _) & _). destruct y as [[v|f]|]; [|split; [discriminate|]|split; auto].
  - split.
    + intros N [f|z]; [reflexivity|]. cbn [subject_of same_subject]. apply not_true_iff_false. intros C.
      apply same_class_sym, in_class_same in C. apply negb_true_iff, not_true_iff_false in N. apply N, existsb_exists.
      exists (of_hole L z). split; [exact C|]. now rewrite Hof.
    + intros H. apply negb_true_iff, not_true_iff_false. intros E. apply existsb_exists in E as (u & Hu & Su).
      destruct (shape_of L u) eqn:Sh; try discriminate.
      match type of Sh with _ = IsHole ?z => apply Hhole in Sh; subst u; specialize (H (OnHole z)) end.
      cbn [subject_of same_subject] in H.
      apply in_class_same, same_class_sym in Hu. congruence.
  - intros H. specialize (H (OnFact f)). cbn in H. now rewrite (proj2 (fact_eqb_eq f f) eq_refl) in H.
Qed.

Lemma conflicting_unnamed s g x : find_group s g = None -> g <> [] ->
  conflicting_in L s g x = conflicting_in L s (name_of_none s) x.
Proof.
  intros F N. destruct (unnamed_alike s g F N) as (_ & Es & Ee).
  unfold conflicting_in, marked, marked_as, same_subject, same_class, class_of. now rewrite Es, Ee.
Qed.

Lemma unmarked_b_iff s : laws L -> unmarked_b L s = true <-> forall g x, conflicting_in L s g x = false.
Proof.
  intros Laws. unfold unmarked_b. rewrite forallb_forall.
  transitivity (forall g, In g (names_read s) -> forall x, conflicting_in L s g x = false).
  - apply Morphisms_Prop.all_iff_morphism; intros g. apply imp_iff_compat_l. rewrite forallb_forall.
    unfold conflicting_in, marked, marked_as. split.
    + intros H x. apply not_true_iff_false. intros E. apply existsb_exists in E as (e & He & E).
      specialize (H e He). rewrite (unmarked_entry_iff s g (snd e) Laws) in H. now rewrite H in E.
    + intros H e He. apply (unmarked_entry_iff s g (snd e) Laws). intros x. apply not_true_iff_false. intros E.
      specialize (H x). rewrite <- not_true_iff_false in H. apply H, existsb_exists. now exists e.
  - symmetry. apply names_read_cover. intros g F N H x. rewrite conflicting_unnamed by auto. apply H.
Qed.

Theorem quiet_b_iff s : laws L -> quiet_b L s = true <-> quiet L s.
Proof.
  intros Laws. unfold quiet_b, quiet. rewrite andb_true_iff, unmarked_b_iff, clash_free_b_iff by exact Laws. reflexivity.
Qed.

Theorem one_head_each_b_iff s : laws L -> one_head_each_b L s = true <-> one_head_each L s.
Proof.
  intros Laws. pose proof Laws as ((Hof & _) & _). unfold one_head_each_b, one_head_each. rewrite forallb_forall.
  transitivity (forall g, In g (names_read s) -> failed_at s g = false -> forall x, length (heads_of L s g x) <= 1).
  - apply Morphisms_Prop.all_iff_morphism; intros g. apply imp_iff_compat_l. rewrite orb_true_iff, forallb_forall. split.
    + intros [Fa|H] Fg x; [congruence|].
      destruct (in_dec hole_dec x (holes_of L (flat_map (fun e => [one e; other e]) (store_at s g)))) as [Hx|N].
      * now apply Nat.leb_le, H.
      * assert (U : ~ In (of_hole L x) (flat_map (fun e => [one e; other e]) (store_at s g))).
        { intros Hv. apply N. unfold holes_of. apply in_flat_map. exists (of_hole L x). rewrite Hof. split; [exact Hv|now left]. }
        unfold heads_of, class_values, class_of. rewrite (class_in_unnamed _ _ (unnamed_of_values _ _ U)).
        cbn. rewrite Hof. cbn. auto.
    + intros H. destruct (failed_at s g) eqn:Fg; [now left|right]. intros x _. apply Nat.leb_le, H; reflexivity.
  - symmetry. transitivity (forall g, failed_at s g = false -> forall x, length (heads_of L s g x) <= 1); [firstorder|].
    apply names_read_cover. intros g F N H Fg x. destruct (unnamed_alike s g F N) as (Ef & Es & _).
    unfold heads_of, class_values, class_of. rewrite Es. apply H. congruence.
Qed.

(* ------------------------------------------------------------ alike *)

Lemma told_alike_b_iff a b : told_alike_b (@same) a b = true <-> told_alike a b.
Proof. unfold told_alike_b, told_alike. rewrite andb_true_iff, value_eqb_eq, same_list_iff. tauto. Qed.

(* A fact neither group holds is held by neither. *)
Lemma facts_alike_iff (h k : list (fact * told)) :
  forallb (fun f => option_same (told_alike_b (@same)) (assoc fact_eqb h f) (assoc fact_eqb k f)) (map fst (h ++ k)) = true <->
  forall f, option_rel told_alike (assoc fact_eqb h f) (assoc fact_eqb k f).
Proof.
  rewrite forallb_forall. split.
  - intros H f. destruct (in_dec fact_dec f (map fst (h ++ k))) as [Hin|N].
    + apply (option_same_iff _ _ _ _ told_alike_b_iff), H, Hin.
    + rewrite map_app in N. rewrite !assoc_absent; [exact I| |]; intros Hin; apply N, in_or_app; auto.
  - intros H f _. apply (option_same_iff _ _ _ _ told_alike_b_iff), H.
Qed.

Lemma group_alike_b_iff h k : group_alike_b (@same) h k = true <-> group_alike h k.
Proof.
  unfold group_alike_b, group_alike. rewrite !andb_true_iff, !same_path_eq, !same_spec, facts_alike_iff, !same_list_iff.
  tauto.
Qed.

Lemma group_alike_top_b_iff h k : group_alike_top_b (@same) h k = true <-> group_alike_top h k.
Proof.
  unfold group_alike_top_b, group_alike_top. destruct (main h) as [[r|]|]; try apply group_alike_b_iff.
  rewrite !andb_true_iff, !same_path_eq, !same_spec. tauto.
Qed.

(* The classes of two lists, compared over the values they name. *)
Lemma closures_alike_b_iff l1 l2 : closures_alike_b l1 l2 = true <-> forall v w, In w (class_in l1 v) <-> In w (class_in l2 v).
Proof.
  unfold closures_alike_b. rewrite forallb_forall. split.
  - intros H v. destruct (in_dec value_dec v (flat_map (fun e => [one e; other e]) (l1 ++ l2))) as [Hv|N];
      [now apply same_values_iff, H|].
    assert (N1 : ~ In v (flat_map (fun e => [one e; other e]) l1))
      by (intros Hv; apply N; rewrite flat_map_app; apply in_or_app; now left).
    assert (N2 : ~ In v (flat_map (fun e => [one e; other e]) l2))
      by (intros Hv; apply N; rewrite flat_map_app; apply in_or_app; now right).
    rewrite (class_in_unnamed l1 v (unnamed_of_values l1 v N1)), (class_in_unnamed l2 v (unnamed_of_values l2 v N2)).
    reflexivity.
  - intros H v _. now apply same_values_iff.
Qed.

Lemma kept_aside_alike_b_iff s c gs1 gs2 h k :
  kept_aside_alike_b (@same) s c gs1 gs2 h k = true <-> kept_aside_alike s c gs1 gs2 h k.
Proof.
  unfold kept_aside_alike_b, kept_aside_alike. rewrite !andb_true_iff, group_alike_b_iff, !same_list_iff, closures_alike_b_iff.
  tauto.
Qed.

Lemma waiter_alike_b_iff e f : waiter_alike_b (@same) e f = true <-> waiter_alike e f.
Proof. unfold waiter_alike_b, waiter_alike. rewrite andb_true_iff, same_spec, task_alike_b_iff. tauto. Qed.

Lemma aside_alike_b_iff s c : forall a o1 o2 b, aside_alike_b (@same) s c o1 o2 a b = true <-> aside_alike s c o1 o2 a b.
Proof.
  fix IH 1. intros [x [ts gs ws cs xs]] o1 o2 [y [ts' gs' ws' cs' xs']]. cbn [aside_alike_b].
  rewrite !andb_true_iff, same_path_eq, !matched_same_iff.
  rewrite (matched_iff _ task_alike) by (apply forall_all; intros; apply task_alike_b_iff).
  rewrite (matched_iff _ (kept_aside_alike s c (gs ++ o1) (gs' ++ o2))) by (apply forall_all; intros; apply kept_aside_alike_b_iff).
  rewrite (matched_iff _ waiter_alike) by (apply forall_all; intros; apply waiter_alike_b_iff).
  rewrite (matched_iff _ (aside_alike s c (gs ++ o1) (gs' ++ o2))).
  2: exact ((fix go (l : list set_aside) : Forall (fun u => forall v, aside_alike_b (@same) s c (gs ++ o1) (gs' ++ o2) u v = true <->
                                                                      aside_alike s c (gs ++ o1) (gs' ++ o2) u v) l :=
               match l with [] => Forall_nil _ | u :: l' => Forall_cons _ (IH u (gs ++ o1) (gs' ++ o2)) (go l') end) xs).
  split.
  - intros (((((-> & P1) & P2) & P3) & P4) & H). constructor. now constructor.
  - intros H. inversion H; subst. match goal with Hs : saved_alike _ _ _ _ _ _ |- _ => inversion Hs; subst end. tauto.
Qed.

Lemma conflicts_alike_b_iff a b : conflicts_alike_b (@same) a b = true <->
  (forall c, In c a -> exists d, In d b /\ what_of c = what_of d /\ same_set (from_of c) (from_of d)).
Proof.
  unfold conflicts_alike_b. rewrite forallb_forall. split; intros H c Hc.
  - apply H, existsb_exists in Hc as (d & Hd & E). apply andb_true_iff in E as [E1 E2].
    exists d. split; [exact Hd|]. split; [now apply same_true|now apply same_list_iff].
  - apply existsb_exists. destruct (H c Hc) as (d & Hd & E1 & E2). exists d. split; [exact Hd|].
    apply andb_true_iff. split; [now apply same_spec|now apply same_list_iff].
Qed.

(* ------------------------------------------------------------ views_alike *)

Lemma in_kept_here s g e :
  In e (kept_here s g) <-> match find_group s g with Some h => In e (met_here h) | None => False end.
Proof. unfold kept_here. destruct (find_group s g); reflexivity. Qed.

Lemma subjects_match s g (x y : option subject) :
  match x, y with Some a, Some b => same_subject s g a b | None, None => true | _, _ => false end = true <->
  match x, y with Some a, Some b => same_subject s g a b = true | None, None => True | _, _ => False end.
Proof. destruct x, y; split; easy. Qed.

Lemma kept_in_b_iff s g w x src : kept_in_b (@same) s g w x src = true <-> kept_in s g w x src.
Proof.
  unfold kept_in_b, kept_in. rewrite existsb_exists. split.
  - intros ([[w' from] y] & Hin & E). cbn in E. rewrite !andb_true_iff in E. destruct E as [[E1 E2] E3].
    apply same_true in E1; subst w'. exists from, y. split; [now apply in_kept_here|]. split; [now apply subjects_match|].
    destruct src; [now apply member_iff|exact I].
  - intros (from & y & Hin & E2 & E3). exists (Conflict w from, y). split; [now apply in_kept_here|]. cbn.
    rewrite !andb_true_iff. split; [split; [apply same_refl|now apply subjects_match]|]. destruct src; [now apply member_iff|reflexivity].
Qed.

Lemma same_subject_refl s g x : same_subject s g x x = true.
Proof. destruct x; cbn; [apply same_class_same|now apply fact_eqb_eq]. Qed.

Lemma same_subject_trans s g a b c :
  same_subject s g a b = true -> same_subject s g b c = true -> same_subject s g a c = true.
Proof. destruct a, b, c; cbn; try discriminate; [apply same_class_trans|rewrite !fact_eqb_eq; congruence]. Qed.

Lemma same_subject_classes s1 s2 g a b :
  (forall v w, In w (class_of s1 g v) <-> In w (class_of s2 g v)) -> same_subject s1 g a b = same_subject s2 g a b.
Proof. intros C. destruct a, b; unfold same_subject; try reflexivity. apply eq_iff_eq_true. rewrite !in_class_same. apply C. Qed.

Lemma kept_alike_b_sound s1 s2 g :
  (forall v w, In w (class_of s1 g v) <-> In w (class_of s2 g v)) -> kept_alike_b (@same) s1 s2 g = true ->
  forall w x src, kept_in s1 g w x src -> kept_in s2 g w x src.
Proof.
  intros C K w x src (from & y & Hin & Hx & Hsrc). unfold kept_alike_b in K. rewrite forallb_forall in K.
  specialize (K (Conflict w from, y) (proj2 (in_kept_here _ _ _) Hin)). cbn in K. apply andb_true_iff in K as [K0 K1].
  assert (K2 : kept_in s2 g w y src).
  { apply kept_in_b_iff. destruct src as [u|]; [|exact K0]. rewrite forallb_forall in K1. now apply K1. }
  destruct K2 as (from' & y' & Hin' & Hy & Hsrc'). exists from', y'. split; [exact Hin'|]. split; [|exact Hsrc'].
  destruct x as [a|], y as [b|], y' as [b'|]; try contradiction; try exact I.
  rewrite (same_subject_classes s1 s2) in Hx by exact C. exact (same_subject_trans _ _ _ _ _ Hx Hy).
Qed.

Lemma kept_alike_b_complete s1 s2 g :
  (forall w x src, kept_in s1 g w x src -> kept_in s2 g w x src) -> kept_alike_b (@same) s1 s2 g = true.
Proof.
  intros K. unfold kept_alike_b. apply forallb_forall. intros [[w from] y] Hin. cbn. apply andb_true_iff.
  assert (Own : match y, y with Some a, Some b => same_subject s1 g a b = true | None, None => True | _, _ => False end)
    by (destruct y; [apply same_subject_refl|exact I]).
  apply in_kept_here in Hin. split.
  - apply kept_in_b_iff, K. now exists from, y.
  - apply forallb_forall. intros u Hu. apply kept_in_b_iff, K. now exists from, y.
Qed.

Lemma decisions_undecided s g x :
  (forall e, In e (store_at s g) -> by_rule e = true -> forall v, decided_side L e <> Some (x, v)) ->
  decision_of L s g x = None.
Proof.
  intros H. unfold decision_of. destruct (find _ _) as [h|] eqn:F; [|reflexivity].
  apply find_some in F as [Hh Hf]. exfalso.
  destruct (flat_map _ (layer_equations s h)) as [|w rest] eqn:D; [discriminate|].
  assert (Hw : In w (flat_map (fun e => match decision_in L x e with Some w => [w] | None => [] end) (layer_equations s h)))
    by (rewrite D; now left).
  apply in_flat_map in Hw as (e & He & Hw). unfold decision_in in Hw.
  destruct (by_rule e) eqn:R; [|contradiction]. destruct (decided_side L e) as [[y v]|] eqn:S; [|contradiction].
  destruct (hole_eqb x y) eqn:E; [|contradiction]. apply hole_eqb_eq in E; subst y.
  refine (H e _ R v S). unfold store_at. apply in_flat_map. now exists h.
Qed.

Lemma views_alike_b_iff s1 s2 g : views_alike_b L (@same) s1 s2 g = true <-> views_alike L s1 s2 g.
Proof.
  unfold views_alike_b, views_alike. cbv zeta. rewrite !andb_true_iff.
  set (vs := flat_map (fun e => [one e; other e]) (store_at s1 g ++ store_at s2 g)).
  assert (U : forall v, ~ In v vs -> forall s, In s [s1; s2] -> forall e, In e (store_at s g) -> one e <> v /\ other e <> v).
  { intros v N s Hs. apply unnamed_of_values. intros Hv. apply N. unfold vs. rewrite flat_map_app. apply in_or_app.
    destruct Hs as [<-|[<-|[]]]; auto. }
  (* the classes *)
  assert (Classes : forallb (fun v => same_values (class_of s1 g v) (class_of s2 g v)) vs = true <->
                    forall v w, In w (class_of s1 g v) <-> In w (class_of s2 g v)).
  { rewrite forallb_forall. split.
    - intros H v. destruct (in_dec value_dec v vs) as [Hv|N]; [now apply same_values_iff, H|].
      unfold class_of. rewrite !class_in_unnamed by (apply (U v N); cbn; auto). reflexivity.
    - intros H v _. now apply same_values_iff. }
  (* where each class comes from *)
  assert (Sources : forallb (fun v => same_list (@same) (subject_sources L s1 g (OfValue v)) (subject_sources L s2 g (OfValue v))) vs = true <->
                    forall v src, In src (subject_sources L s1 g (OfValue v)) <-> In src (subject_sources L s2 g (OfValue v))).
  { rewrite forallb_forall. split.
    - intros H v src. destruct (in_dec value_dec v vs) as [Hv|N].
      + destruct (proj1 (same_list_iff _ _) (H v Hv)) as [H1 H2]. split; [apply H1|apply H2].
      + rewrite !sources_unnamed by (apply (U v N); cbn; auto). reflexivity.
    - intros H v _. apply same_list_iff. split; intros src; apply H. }
  (* the decisions *)
  set (decided := flat_map (fun e => match decided_side L e with Some (x, _) => [x] | None => [] end)
                           (filter by_rule (store_at s1 g ++ store_at s2 g))).
  assert (Decisions : forallb (fun x => option_same value_eqb (decision_of L s1 g x) (decision_of L s2 g x)) decided = true <->
                      forall x, decision_of L s1 g x = decision_of L s2 g x).
  { rewrite forallb_forall. split.
    - intros H x. destruct (in_dec hole_dec x decided) as [Hx|N].
      + apply option_rel_eq, (option_same_iff _ _ _ _ value_eqb_eq), H, Hx.
      + assert (D : forall s, In s [s1; s2] -> decision_of L s g x = None).
        { intros s Hs. apply decisions_undecided. intros e He R v S. apply N. unfold decided.
          apply in_flat_map. exists e. split; [apply filter_In; split; [|exact R]|now rewrite S; left].
          apply in_or_app. destruct Hs as [<-|[<-|[]]]; auto. }
        rewrite !D; cbn; auto.
    - intros H x _. apply (option_same_iff _ _ _ _ value_eqb_eq), option_rel_eq, H. }
  (* the holes made *)
  assert (Made : forallb (fun x => Bool.eqb (made_around s1 g x) (made_around s2 g x))
                         (flat_map (made_of s1) (chain s1 g) ++ flat_map (made_of s2) (chain s2 g)) = true <->
                 forall x, made_around s1 g x = made_around s2 g x).
  { rewrite forallb_forall. split.
    - intros H x. destruct (in_dec hole_dec x (flat_map (made_of s1) (chain s1 g) ++ flat_map (made_of s2) (chain s2 g)))
        as [Hx|N]; [now apply eqb_true_iff, H|].
      assert (D : forall s, In s [s1; s2] -> made_around s g x = false).
      { intros s Hs. unfold made_around. apply not_true_iff_false. intros M.
        apply existsb_exists in M as (h & Hh & M). apply existsb_exists in M as (y & Hy & E).
        apply hole_eqb_eq in E; subst y. apply N, in_or_app.
        destruct Hs as [<-|[<-|[]]]; [left|right]; apply in_flat_map; now exists h. }
      rewrite !D; cbn; auto.
    - intros H x _. apply eqb_true_iff, H. }
  rewrite Classes, Sources, Decisions, Made. split.
  - intros (((((C & S) & K1) & K2) & D) & M).
    refine (conj C (conj S (conj _ (conj D M)))). intros w x src. split.
    + now apply (kept_alike_b_sound s1 s2).
    + apply (kept_alike_b_sound s2 s1); [|exact K2]. intros v u. now rewrite C.
  - intros (C & S & K & D & M).
    refine (conj (conj (conj (conj (conj C S) _) _) D) M); apply kept_alike_b_complete; intros w x src; apply K.
Qed.

(* Two states are alike as `alike` reads them. *)
Theorem alike_b_iff s1 s2 : alike_b L (@same) s1 s2 = true <-> alike L s1 s2.
Proof.
  unfold alike_b, alike, asides_alike. rewrite !andb_true_iff.
  rewrite (forallb_unless (fun h => failed_at s1 (gid h)) (fun h => views_alike_b L (@same) s1 s2 (gid h))
             (fun h => views_alike L s1 s2 (gid h))) by (intros; apply views_alike_b_iff).
  rewrite (forallb_unless (fun t => failed_at s1 (group_of t)) (holds_task_here_b L (@same) s2) (holds_task_here L s2))
    by (intros; apply holds_task_here_b_iff).
  rewrite (forallb_unless (fun t => failed_at s2 (group_of t)) (holds_task_here_b L (@same) s1) (holds_task_here L s1))
    by (intros; apply holds_task_here_b_iff).
  rewrite (matched_iff _ group_alike_top) by (apply forall_all; intros; apply group_alike_top_b_iff).
  rewrite (matched_iff _ (fun e1 e2 => aside_alike s1 (up_of s1 (trial_of e1)) [] [] e1 e2))
    by (apply forall_all; intros; apply aside_alike_b_iff).
  rewrite !same_list_iff, matched_same_iff, !conflicts_alike_b_iff, !same_spec.
  assert (Back : (forall d, In d (conflicts s2) -> exists c, In c (conflicts s1) /\ what_of d = what_of c /\
                                                             same_set (from_of d) (from_of c)) <->
                 (forall d, In d (conflicts s2) -> exists c, In c (conflicts s1) /\ what_of c = what_of d /\
                                                             same_set (from_of c) (from_of d))).
  { split; intros H d Hd; destruct (H d Hd) as (c & Hc & E & [S1 S2]); exists c; repeat split; auto. }
  rewrite Back. tauto.
Qed.

End Reflection.
