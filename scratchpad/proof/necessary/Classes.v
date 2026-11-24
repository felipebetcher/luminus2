(* Layer 2, the store: `one_head_parts_one` (EngineStatements.v) with the
   premises it needs. The search (search/holes.sh) checks it on every
   state of its named programs, running and explaining.

   `one_head_parts_one_given`: two values of one head in one class have
   their parts in one class, part by part, where no equation of the
   language runs; in a view that has not failed, of a class that met no
   conflict, whose values with a head have one head over one number of
   parts. A class that met a conflict, and explaining a group that
   failed, take in what is told of them and meet it no more; a read by
   head reads a class of one head
   (fixpoint/findings/one_head_parts_one-classes.md).

   The proof is an invariant of the tell's meeting (`equate`, `meet`,
   `meet_one`), as congruence closure is proved (Nelson and Oppen, 1980;
   Downey, Sethi and Tarjan, 1980): every view is met up to a list of
   meetings still to take (`met`), where two values of one head in one
   class have their parts joined by the classes and those meetings. A
   tell adds one equality, which leaves owed the meetings of the two
   classes in its view and in each view inside that holds more of them,
   and each meeting takes apart the two canonical members, owing the
   tells of their parts. The meetings end before `meeting_depth` runs
   out: each level of them joins two classes of some view, and the
   classes of the views over the values the tell can reach number fewer
   than it allows (`classes_left`).

   Cost: none; these are proofs. *)
From Stdlib Require Import List Bool PeanoNat Arith Lia Relations.
From Proof Require Import Engine EngineStatements EngineLayer1 fixpoint.Information fixpoint.lemmas.Foundations
  fixpoint.lemmas.Classes fixpoint.lemmas.Equate.
From Proof Require fixpoint.lemmas.Covering.
Import ListNotations.

Section Classes.
Variable L : language.

(* Every value of [v]'s class in [g]'s view with a head has head [h] over
   [n] parts. *)
Definition one_shape (s : state) (g : list nat) (v : value) (h : head) (n : nat) : Prop :=
  forall u h' us, In u (class_of s g v) -> shape_of L u = HeadOver h' us -> h' = h /\ length us = n.

Definition one_head_parts_one_given : Prop :=
  forall s g v w h ps qs i p q, laws L -> reached L s ->
    (forall t, In t (tasks s) -> match stack t with EquationOf _ _ _ _ :: _ => False | _ => True end) ->
    failed_at s g = false -> marked s g (OfValue v) = false -> one_shape s g v h (length ps) ->
    same_class s g v w = true -> shape_of L v = HeadOver h ps -> shape_of L w = HeadOver h qs ->
    nth_error ps i = Some p -> nth_error qs i = Some q ->
    same_class s g p q = true.

(* ------------------------------------------------------------ meetings owed *)

(* A meeting owed: two values to be joined in a group's view, and so in
   every view inside it. *)
Definition pending := list (list nat * value * value).

(* [x] and [y] joined in [k]'s view by its classes and the meetings owed
   to it. *)
Definition joined (s : state) (k : list nat) (Q : pending) : value -> value -> Prop :=
  clos_refl_sym_trans value (fun x y => same_class s k x y = true \/ exists j, In j (chain s k) /\ In (j, x, y) Q).

(* Two values of one head over as many parts have their parts joined,
   part by part. *)
Definition parts_joined (s : state) k (Q : pending) (v w : value) : Prop :=
  forall h ps qs, shape_of L v = HeadOver h ps -> shape_of L w = HeadOver h qs -> length ps = length qs ->
    forall i p q, nth_error ps i = Some p -> nth_error qs i = Some q -> joined s k Q p q.

(* [k]'s view is met: two values of one head in a class of it that the
   statement reads have their parts joined. *)
Definition view_met (s : state) k (Q : pending) : Prop :=
  forall v w h ps, failed_at s k = false -> marked s k (OfValue v) = false -> shape_of L v = HeadOver h ps ->
    one_shape s k v h (length ps) -> same_class s k v w = true -> parts_joined s k Q v w.

(* Every pair a meeting posted on [k]'s chain has its parts joined. *)
Definition posts_met (s : state) k (Q : pending) : Prop :=
  forall j x y, In j (chain s k) -> In (Equated x y) (posted_of s j) -> parts_joined s k Q x y.

Definition met (s : state) (Q : pending) : Prop :=
  forall k, In k (map gid (groups s)) -> view_met s k Q /\ posts_met s k Q.

(* Each chain holds the chain of every group on it. *)
Definition nested (s : state) : Prop := forall k j, In j (chain s k) -> incl (chain s j) (chain s k).

(* ------------------------------------------------------------ joined *)

Lemma joined_step s k Q x y : same_class s k x y = true -> joined s k Q x y.
Proof. intros H. apply rst_step. now left. Qed.

Lemma joined_owed s k Q j x y : In j (chain s k) -> In (j, x, y) Q -> joined s k Q x y.
Proof. intros Hj Hq. apply rst_step. right. now exists j. Qed.

Lemma joined_sym s k Q x y : joined s k Q x y -> joined s k Q y x.
Proof. apply rst_sym. Qed.

Lemma joined_trans s k Q x y z : joined s k Q x y -> joined s k Q y z -> joined s k Q x z.
Proof. apply rst_trans. Qed.

(* A joined relation that each edge of one is in. *)
Lemma joined_by (R : value -> value -> Prop) s k Q x y :
  (forall a b, same_class s k a b = true \/ (exists j, In j (chain s k) /\ In (j, a, b) Q) -> R a b) ->
  (forall a, R a a) -> (forall a b, R a b -> R b a) -> (forall a b c, R a b -> R b c -> R a c) ->
  joined s k Q x y -> R x y.
Proof.
  intros E Rf Sy Tr H. induction H as [a b H|a|a b _ IH|a b c _ IH1 _ IH2]; eauto.
Qed.

Lemma joined_incl s k Q Q' x y : incl Q Q' -> joined s k Q x y -> joined s k Q' x y.
Proof.
  intros I. apply joined_by; [|apply rst_refl|apply rst_sym|apply rst_trans].
  intros a b [H|(j & Hj & Hq)]; [now apply joined_step|]. eapply joined_owed; [exact Hj|now apply I].
Qed.

Lemma joined_grown ok s r k Q x y : Forall2 (group_grown ok) (groups s) (groups r) ->
  joined s k Q x y -> joined r k Q x y.
Proof.
  intros G. apply joined_by; [|apply rst_refl|apply rst_sym|apply rst_trans].
  intros a b [H|(j & Hj & Hq)]; [apply joined_step; exact (same_class_grown _ _ _ G _ _ _ H)|].
  eapply joined_owed; [rewrite (chain_grown _ _ _ G); exact Hj|exact Hq].
Qed.

(* Owed meetings each held by [R'] where [R] held them. *)
Lemma joined_swap s k Q Q' x y :
  (forall j a b, In (j, a, b) Q -> In (j, a, b) Q' \/ In (j, b, a) Q') -> joined s k Q x y -> joined s k Q' x y.
Proof.
  intros I. apply joined_by; [|apply rst_refl|apply rst_sym|apply rst_trans].
  intros a b [H|(j & Hj & Hq)]; [now apply joined_step|].
  destruct (I _ _ _ Hq) as [H|H]; [now apply (joined_owed _ _ _ j)|apply rst_sym; now apply (joined_owed _ _ _ j)].
Qed.

(* ------------------------------------------------------------ views inside *)

Lemma store_nested s k j : nested s -> In j (chain s k) -> incl (store_at s j) (store_at s k).
Proof.
  intros N Hj e He. unfold store_at in *. apply in_flat_map in He as (y & Hy & He).
  apply in_flat_map. exists y. split; [exact (N k j Hj y Hy)|exact He].
Qed.

Lemma class_nested s k j v u : nested s -> In j (chain s k) -> In u (class_of s j v) -> In u (class_of s k v).
Proof.
  intros N Hj. unfold class_of. apply classes_grow. intros e He.
  apply fixpoint.lemmas.Covering.in_class_in. exact (store_nested s k j N Hj e He).
Qed.

Lemma same_class_nested s k j a b : nested s -> In j (chain s k) -> same_class s j a b = true -> same_class s k a b = true.
Proof. intros N Hj. rewrite !in_class_same. now apply class_nested. Qed.

Lemma joined_nested s k j Q x y : nested s -> In j (chain s k) -> joined s j Q x y -> joined s k Q x y.
Proof.
  intros N Hj. apply joined_by; [|apply rst_refl|apply rst_sym|apply rst_trans].
  intros a b [H|(i & Hi & Hq)]; [apply joined_step; exact (same_class_nested _ _ _ _ _ N Hj H)|].
  eapply joined_owed; [exact (N k j Hj i Hi)|exact Hq].
Qed.

(* Meetings owed that the classes hold already are owed no more. *)
Lemma joined_discharge s k P Q x y : nested s -> (forall j a b, In (j, a, b) P -> same_class s j a b = true) ->
  joined s k (P ++ Q) x y -> joined s k Q x y.
Proof.
  intros N D. apply joined_by; [|apply rst_refl|apply rst_sym|apply rst_trans].
  intros a b [H|(j & Hj & Hq)]; [now apply joined_step|].
  apply in_app_or in Hq as [Hq|Hq]; [|now apply (joined_owed _ _ _ j)].
  apply joined_step. exact (same_class_nested _ _ _ _ _ N Hj (D _ _ _ Hq)).
Qed.

Lemma parts_joined_by s k Q Q' v w : (forall x y, joined s k Q x y -> joined s k Q' x y) ->
  parts_joined s k Q v w -> parts_joined s k Q' v w.
Proof. intros I H h ps qs Hv Hw Hl i p q Hp Hq. apply I. exact (H h ps qs Hv Hw Hl i p q Hp Hq). Qed.

Lemma met_incl s Q Q' : incl Q Q' -> met s Q -> met s Q'.
Proof.
  intros I M k Hk. destruct (M k Hk) as [V P]. split.
  - intros v w h ps F Mk Sv O C. apply (parts_joined_by s k Q); [intros; now apply (joined_incl _ _ Q)|].
    exact (V v w h ps F Mk Sv O C).
  - intros j x y Hj Hp. apply (parts_joined_by s k Q); [intros; now apply (joined_incl _ _ Q)|]. exact (P j x y Hj Hp).
Qed.

Lemma met_discharge s P Q : nested s -> (forall j a b, In (j, a, b) P -> same_class s j a b = true) ->
  met s (P ++ Q) -> met s Q.
Proof.
  intros N D M k Hk. destruct (M k Hk) as [V P']. split.
  - intros v w h ps F Mk Sv O C. apply (parts_joined_by s k (P ++ Q)); [intros; now apply (joined_discharge _ _ P)|].
    exact (V v w h ps F Mk Sv O C).
  - intros j x y Hj Hp. apply (parts_joined_by s k (P ++ Q)); [intros; now apply (joined_discharge _ _ P)|].
    exact (P' j x y Hj Hp).
Qed.

(* ------------------------------------------------------------ marks *)

Lemma entries_around_grown ok s r k : Forall2 (group_grown ok) (groups s) (groups r) ->
  entries_around r k = entries_around s k.
Proof.
  intros G. unfold entries_around. rewrite (chain_grown _ _ _ G). apply flat_map_ext. intros x.
  pose proof (find_group_grown _ _ _ G x) as F.
  destruct (find_group s x) as [h|], (find_group r x) as [h'|]; try contradiction; [|reflexivity].
  destruct F as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & M & _). exact M.
Qed.

Lemma same_subject_grown ok s r k x y : Forall2 (group_grown ok) (groups s) (groups r) ->
  same_subject s k x y = true -> same_subject r k x y = true.
Proof. intros G. destruct x, y; cbn; try discriminate; [apply (same_class_grown _ _ _ G)|tauto]. Qed.

Lemma marked_as_grown ok s r k kind x : Forall2 (group_grown ok) (groups s) (groups r) ->
  marked_as s k kind x = true -> marked_as r k kind x = true.
Proof.
  intros G. unfold marked_as. rewrite (entries_around_grown _ _ _ _ G). rewrite !existsb_exists.
  intros (e & He & H). exists e. split; [exact He|]. apply andb_prop in H as [H1 H2]. rewrite H1. cbn.
  destruct (snd e); [|discriminate]. exact (same_subject_grown _ _ _ _ _ _ G H2).
Qed.

Lemma same_subject_class s k v w y : same_class s k v w = true ->
  same_subject s k (OfValue v) y = same_subject s k (OfValue w) y.
Proof.
  intros C. destruct y as [u|f]; cbn; [|reflexivity].
  apply Bool.eq_true_iff_eq. split; intros H.
  - exact (same_class_trans _ _ _ _ _ (same_class_sym _ _ _ _ C) H).
  - exact (same_class_trans _ _ _ _ _ C H).
Qed.

Lemma marked_as_class s k kind v w : same_class s k v w = true ->
  marked_as s k kind (OfValue v) = marked_as s k kind (OfValue w).
Proof.
  intros C. unfold marked_as. apply existsb_ext. intros e. destruct (snd e); [|reflexivity].
  now rewrite (same_subject_class _ _ _ _ _ C).
Qed.

Lemma entries_around_nested s k j : nested s -> In j (chain s k) -> incl (entries_around s j) (entries_around s k).
Proof.
  intros N Hj e He. unfold entries_around in *. apply in_flat_map in He as (y & Hy & He).
  apply in_flat_map. exists y. split; [exact (N k j Hj y Hy)|exact He].
Qed.

Lemma marked_as_nested s k j kind x : nested s -> In j (chain s k) -> marked_as s j kind x = true -> marked_as s k kind x = true.
Proof.
  intros N Hj. unfold marked_as. rewrite !existsb_exists. intros (e & He & H). exists e.
  split; [exact (entries_around_nested _ _ _ N Hj e He)|]. apply andb_prop in H as [H1 H2]. rewrite H1. cbn.
  destruct (snd e) as [y|]; [|discriminate]. destruct x, y; cbn in *; try discriminate; [|exact H2].
  exact (same_class_nested _ _ _ _ _ N Hj H2).
Qed.

Lemma marked_of_kind s k kind x : marked_as s k kind x = true -> marked s k x = true.
Proof.
  unfold marked, marked_as. rewrite !existsb_exists. intros (e & He & H). exists e. split; [exact He|].
  apply andb_prop in H as [_ H]. exact H.
Qed.

(* ------------------------------------------------------------ one equality added *)

Section Added.
Variables (l l' : list equality) (e0 : equality).
Hypothesis Hl : forall e, In e l' -> In e l \/ e = e0.

Let A := one e0.
Let B := other e0.
Let K := connected (pairs l).

Lemma connected_added u w : connected (pairs l') u w ->
  K u w \/ (K u A /\ K B w) \/ (K u B /\ K A w).
Proof.
  unfold K. intros H. induction H as [x y E|x|x y z _ IH1 _ IH2].
  - assert (C : forall a b, In (a, b) (pairs l') -> K a b \/ (a = A /\ b = B)).
    { intros a b Hab. apply in_map_iff in Hab as (e & Ee & He). injection Ee as <- <-.
      destruct (Hl e He) as [H|H]; [left; apply rt_step; left; apply in_map_iff; now exists e|right; now subst]. }
    destruct E as [E|E]; destruct (C _ _ E) as [H|[-> ->]].
    + now left.
    + right; left; split; apply rt_refl.
    + left; now apply connected_sym.
    + right; right; split; apply rt_refl.
  - left; apply rt_refl.
  - unfold K in *.
    destruct IH1 as [H1|[[H1 H1']|[H1 H1']]], IH2 as [H2|[[H2 H2']|[H2 H2']]].
    + left; eapply rt_trans; eassumption.
    + right; left; split; [eapply rt_trans; eassumption|exact H2'].
    + right; right; split; [eapply rt_trans; eassumption|exact H2'].
    + right; left; split; [exact H1|eapply rt_trans; eassumption].
    + left. eapply rt_trans; [exact H1|]. eapply rt_trans; [apply connected_sym; eapply rt_trans; [exact H1'|exact H2]|exact H2'].
    + left. eapply rt_trans; [exact H1|exact H2'].
    + right; right; split; [exact H1|eapply rt_trans; eassumption].
    + left. eapply rt_trans; [exact H1|exact H2'].
    + right; right; split; [exact H1|exact H2'].
Qed.
End Added.

(* ------------------------------------------------------------ the canonical member *)

Lemma head_eqb_true h k : head_eqb h k = true -> h = k.
Proof. destruct h, k; cbn. intros E. apply Nat.eqb_eq in E. now subst. Qed.

Lemma head_eqb_refl h : head_eqb h h = true.
Proof. destruct h; cbn. apply Nat.eqb_refl. Qed.

Lemma least_by_in {X} (lt : X -> X -> bool) l x : least_by lt l = Some x -> In x l.
Proof.
  destruct l as [|x0 rest]; cbn; [discriminate|]. intros E. injection E as <-.
  assert (G : forall lo, In lo (x0 :: rest) -> forall r, incl r rest -> In (fold_left (fun lo u => if lt u lo then u else lo) r lo) (x0 :: rest)).
  { intros lo Hlo r. revert lo Hlo. induction r as [|u r IH]; intros lo Hlo I; cbn; [exact Hlo|].
    apply IH; [destruct (lt u lo); [right; apply I; now left|exact Hlo]|intros z Hz; apply I; now right]. }
  apply G; [now left|apply incl_refl].
Qed.

(* Every value with a head in [vs] has head [h] over [n] parts: the heads
   [vs] has are [h] alone, or none. *)
Lemma heads_one vs h n : (forall u h' us, In u vs -> shape_of L u = HeadOver h' us -> h' = h /\ length us = n) ->
  (exists v ps, In v vs /\ shape_of L v = HeadOver h ps) -> heads_in L vs = [(h, n)].
Proof.
  intros All Ex. unfold heads_in.
  set (F := fun acc v => match shape_of L v with
                         | HeadOver h0 ps => if existsb (fun e => head_eqb (fst e) h0) acc then acc else acc ++ [(h0, length ps)]
                         | _ => acc end).
  assert (G : forall l acc, incl l vs -> (acc = [] \/ acc = [(h, n)]) ->
            (fold_left F l acc = [(h, n)] \/ (fold_left F l acc = [] /\ acc = [] /\ forall u, In u l -> forall h' ps, shape_of L u <> HeadOver h' ps))).
  { induction l as [|u l IH]; intros acc I Hacc; cbn.
    - destruct Hacc as [-> | ->]; [right; repeat split; intros u0 Hu0; destruct Hu0|now left].
    - assert (Step : F acc u = [] /\ acc = [] /\ (forall h' ps, shape_of L u <> HeadOver h' ps) \/ F acc u = [(h, n)]).
      { unfold F. destruct (shape_of L u) as [x|h0 ps| |] eqn:Su; try (destruct Hacc as [-> | ->]; [left; repeat split; discriminate|now right]).
        destruct (All u h0 ps (I u (or_introl eq_refl)) Su) as [-> Hn].
        destruct Hacc as [-> | ->]; cbn; right; [now rewrite Hn|now rewrite head_eqb_refl]. }
      assert (I' : incl l vs) by (intros z Hz; apply I; now right).
      destruct Step as [(E & -> & Nu)|E].
      + destruct (IH (F [] u) I' (or_introl E)) as [H|(H & H1 & H2)]; [now left|right].
        repeat split; [exact H|]. intros z [<- | Hz]; [exact Nu|now apply H2].
      + destruct (IH (F acc u) I' (or_intror E)) as [H|(_ & H1 & _)]; [now left|rewrite E in H1; discriminate]. }
  destruct (G vs [] (incl_refl _) (or_introl eq_refl)) as [H|(_ & _ & H)]; [exact H|].
  destruct Ex as (v & ps & Hv & Sv). exfalso. exact (H v Hv h ps Sv).
Qed.

(* So the canonical member is a value of that head. *)
Lemma canonical_head vs h n v ps : (forall u h' us, In u vs -> shape_of L u = HeadOver h' us -> h' = h /\ length us = n) ->
  In v vs -> shape_of L v = HeadOver h ps ->
  exists x xs, canonical L vs = Some x /\ In x vs /\ shape_of L x = HeadOver h xs /\ length xs = n.
Proof.
  intros All Hv Sv. unfold canonical, the_head. rewrite (heads_one vs h n All (ex_intro _ v (ex_intro _ ps (conj Hv Sv)))).
  destruct (least_by (value_before L) (filter (has_head L h) vs)) as [x|] eqn:E.
  - pose proof (least_by_in _ _ _ E) as Hx. apply filter_In in Hx as [Hx Hh]. unfold has_head in Hh.
    destruct (shape_of L x) as [|h0 xs| |] eqn:Sx; try discriminate. apply head_eqb_true in Hh as <-.
    exists x, xs. destruct (All x h xs Hx Sx) as [_ Hn]. repeat split; assumption.
  - exfalso. assert (In v (filter (has_head L h) vs)) as Hf
      by (apply filter_In; split; [exact Hv|unfold has_head; rewrite Sv; apply head_eqb_refl]).
    destruct (filter (has_head L h) vs); [contradiction|discriminate].
Qed.

(* ------------------------------------------------------------ the classes left *)

(* The values of [U] that no later value of [U] is [R] to: one for each
   class of [R] that [U] meets. *)
Fixpoint apart_count (R : value -> value -> bool) (U : list value) : nat :=
  match U with [] => 0 | u :: rest => (if existsb (R u) rest then 0 else 1) + apart_count R rest end.

Lemma apart_count_le R U : apart_count R U <= length U.
Proof. induction U as [|u U IH]; cbn; [lia|destruct (existsb (R u) U); lia]. Qed.

Lemma apart_count_mono (R R' : value -> value -> bool) U :
  (forall u v, In u U -> In v U -> R u v = true -> R' u v = true) -> apart_count R' U <= apart_count R U.
Proof.
  induction U as [|u U IH]; intros H; cbn; [lia|].
  assert (IH' : apart_count R' U <= apart_count R U) by (apply IH; intros a b Ha Hb Hr; apply H; [now right|now right|exact Hr]).
  destruct (existsb (R u) U) eqn:E; [|destruct (existsb (R' u) U); lia].
  apply existsb_exists in E as (x & Hx & Ex).
  assert (E' : existsb (R' u) U = true) by (apply existsb_exists; exists x; split; [exact Hx|apply H; [now left|now right|exact Ex]]).
  rewrite E'. lia.
Qed.

Lemma value_eq_dec (a b : value) : {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Qed.

(* Two values of [U] that [R] keeps apart and [R'] joins: one class fewer. *)
Lemma apart_count_drop (R R' : value -> value -> bool) U a b :
  (forall x, R x x = true) -> (forall x y, R x y = true -> R y x = true) -> (forall x y z, R x y = true -> R y z = true -> R x z = true) ->
  (forall x y, R' x y = true -> R' y x = true) -> (forall x y z, R' x y = true -> R' y z = true -> R' x z = true) ->
  (forall u v, In u U -> In v U -> R u v = true -> R' u v = true) ->
  In a U -> In b U -> R a b = false -> R' a b = true -> apart_count R' U < apart_count R U.
Proof.
  intros Rr Rs Rt R's R't. revert a b. induction U as [|u U IH]; intros a b Inc Ha Hb Nab Jab; [destruct Ha|].
  assert (Inc' : forall x y, In x U -> In y U -> R x y = true -> R' x y = true) by (intros x y Hx Hy Hr; apply Inc; [now right|now right|exact Hr]).
  assert (Le : apart_count R' U <= apart_count R U) by (apply apart_count_mono; exact Inc').
  assert (Head : (if existsb (R' u) U then 0 else 1) <= (if existsb (R u) U then 0 else 1)).
  { destruct (existsb (R u) U) eqn:E; [|destruct (existsb (R' u) U); lia].
    apply existsb_exists in E as (x & Hx & Ex).
    rewrite (proj2 (existsb_exists _ _) (ex_intro _ x (conj Hx (Inc u x (or_introl eq_refl) (or_intror Hx) Ex)))). lia. }
  (* [x] is [u] and nowhere after; [y] is after *)
  assert (One : forall x y, x = u -> In y U -> R x y = false -> R' x y = true ->
                  apart_count R' (u :: U) < apart_count R (u :: U)).
  { intros x y -> Hy Nxy Jxy. cbn. destruct (existsb (R u) U) eqn:E.
    - apply existsb_exists in E as (c & Hc & Ec).
      assert (Ncy : R c y = false) by (destruct (R c y) eqn:Q; [rewrite (Rt _ _ _ Ec Q) in Nxy; discriminate|reflexivity]).
      assert (Jcy : R' c y = true) by (apply (R't _ u); [apply R's, Inc; [now left|now right|exact Ec]|exact Jxy]).
      pose proof (IH c y Inc' Hc Hy Ncy Jcy). lia.
    - rewrite (proj2 (existsb_exists _ _) (ex_intro _ y (conj Hy Jxy))). lia. }
  destruct (in_dec value_eq_dec a U) as [Ha'|Ha'], (in_dec value_eq_dec b U) as [Hb'|Hb'].
  - pose proof (IH a b Inc' Ha' Hb' Nab Jab). cbn. lia.
  - destruct Hb as [<-|Hb]; [|contradiction]. apply (One u a eq_refl Ha').
    + destruct (R u a) eqn:Q; [rewrite (Rs _ _ Q) in Nab; discriminate|reflexivity].
    + now apply R's.
  - destruct Ha as [<-|Ha]; [|contradiction]. exact (One u b eq_refl Hb' Nab Jab).
  - destruct Ha as [<-|Ha]; [|contradiction]. destruct Hb as [<-|Hb]; [|contradiction]. rewrite Rr in Nab; discriminate.
Qed.
End Classes.
