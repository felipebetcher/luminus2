(* Layer 2, the store: `one_head_parts_one` (EngineStatements.v). The
   search (search/holes.sh) checks it on every state of its named
   programs, running and explaining.

   The proof is an invariant of the tell's meeting (`equate`, `meet`,
   `meet_one`), as congruence closure is proved (Nelson and Oppen, 1980;
   Downey, Sethi and Tarjan, 1980): every view is met up to a list of
   meetings still to take (`met`), where two values of one head in one
   class have their parts joined by the classes and those meetings. A
   tell adds one equality, which leaves owed the meetings of the two
   classes in its view and in each view inside that holds more of them,
   and each meeting takes apart the two canonical members, owing the
   tells of their parts. The meetings end before `meeting_depth` runs
   out: each level of them joins two classes of some group's own layer,
   and the classes of the layers over the values the tell can reach
   number fewer than it allows (`classes_left`).

   `one_head_parts_one_holds` proves the statement from
   `reached_met`: every state a run reaches is met with nothing owed.
   That every step keeps it is open, a tell's meeting included; the search
   checks `reached_met` on every state it reaches.

   Cost: none; these are proofs. *)
From Stdlib Require Import List Bool PeanoNat Arith Lia Relations.
From Proof Require Import Engine EngineStatements EngineLayer1 fixpoint.Information fixpoint.lemmas.Foundations
  fixpoint.lemmas.Classes fixpoint.lemmas.Equate.
From Proof Require fixpoint.lemmas.Covering.
Import ListNotations.

Section Classes.
Variable L : language.

Local Abbreviation one_shape := (one_shape L).

(* ------------------------------------------------------------ meetings owed *)

(* A meeting owed: two values to be joined in a group's view, and so in
   every view inside it. *)
Definition pending := list (list nat * value * value).

(* [x] and [y] joined in [k]'s view by its classes and the meetings owed
   to it. *)
Definition joined (s : state) (k : list nat) (Q : pending) : value -> value -> Prop :=
  clos_refl_sym_trans value (fun x y => same_class s k x y = true \/ exists j, In j (chain s k) /\ In (j, x, y) Q).

(* Two values of one key over as many parts have their parts joined,
   part by part. *)
Definition parts_joined (s : state) k (Q : pending) (v w : value) : Prop :=
  forall h h' ps qs, shape_of L v = HeadOver h ps -> shape_of L w = HeadOver h' qs -> head_key L h = head_key L h' ->
    length ps = length qs ->
    forall i p q, nth_error ps i = Some p -> nth_error qs i = Some q -> joined s k Q p q.

(* [k]'s view is met: two values of one key in a class of it that the
   statement reads have their parts joined. *)
Definition view_met (s : state) k (Q : pending) : Prop :=
  forall v w h ps, failed_at s k = false -> marked s k (OfValue v) = false -> shape_of L v = HeadOver h ps ->
    one_shape s k v (head_key L h) (length ps) -> same_class s k v w = true -> parts_joined s k Q v w.

(* Every pair a meeting posted on [k]'s chain has its parts joined. *)
Definition posts_met (s : state) k (Q : pending) : Prop :=
  forall j x y, In j (chain s k) -> In (Equated x y) (posted_of s j) -> parts_joined s k Q x y.

(* Every view met up to [Qv], and every pair posted up to [Qp]. *)
Definition met2 (s : state) (Qv Qp : pending) : Prop :=
  forall k, In k (map gid (groups s)) -> view_met s k Qv /\ posts_met s k Qp.

Definition met (s : state) (Q : pending) : Prop := met2 s Q Q.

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
Proof. intros I H h h' ps qs Hv Hw Hk Hl i p q Hp Hq. apply I. exact (H h h' ps qs Hv Hw Hk Hl i p q Hp Hq). Qed.

Lemma met2_by s Qv Qp Qv' Qp' :
  (forall k x y, joined s k Qv x y -> joined s k Qv' x y) -> (forall k x y, joined s k Qp x y -> joined s k Qp' x y) ->
  met2 s Qv Qp -> met2 s Qv' Qp'.
Proof.
  intros Iv Ip M k Hk. destruct (M k Hk) as [V P]. split.
  - intros v w h ps F Mk Sv O C. apply (parts_joined_by s k Qv); [apply Iv|]. exact (V v w h ps F Mk Sv O C).
  - intros j x y Hj Hp. apply (parts_joined_by s k Qp); [apply Ip|]. exact (P j x y Hj Hp).
Qed.

Lemma met2_incl s Qv Qp Qv' Qp' : incl Qv Qv' -> incl Qp Qp' -> met2 s Qv Qp -> met2 s Qv' Qp'.
Proof. intros Iv Ip. apply met2_by; intros; [now apply (joined_incl _ _ Qv)|now apply (joined_incl _ _ Qp)]. Qed.

Lemma met2_discharge s P Qv Qp : nested s -> (forall j a b, In (j, a, b) P -> same_class s j a b = true) ->
  met2 s (P ++ Qv) (P ++ Qp) -> met2 s Qv Qp.
Proof. intros N D. apply met2_by; intros; now apply (joined_discharge _ _ P). Qed.

(* ------------------------------------------------------------ marks *)

Lemma entries_around_grown ok s r k : Forall2 (group_grown ok) (groups s) (groups r) ->
  incl (entries_around s k) (entries_around r k).
Proof.
  intros G. unfold entries_around. rewrite (chain_grown _ _ _ G). intros e He.
  apply in_flat_map in He as (x & Hx & He). apply in_flat_map. exists x. split; [exact Hx|].
  pose proof (find_group_grown _ _ _ G x) as F.
  destruct (find_group s x) as [h|], (find_group r x) as [h'|]; try contradiction; try destruct He as [].
  destruct F as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & M & _). exact (M e He).
Qed.

Lemma same_subject_grown ok s r k x y : Forall2 (group_grown ok) (groups s) (groups r) ->
  same_subject s k x y = true -> same_subject r k x y = true.
Proof. intros G. destruct x, y; cbn; try discriminate; [apply (same_class_grown _ _ _ G)|tauto]. Qed.

Lemma marked_as_grown ok s r k kind x : Forall2 (group_grown ok) (groups s) (groups r) ->
  marked_as s k kind x = true -> marked_as r k kind x = true.
Proof.
  intros G. unfold marked_as. rewrite !existsb_exists.
  intros (e & He & H). exists e. split; [exact (entries_around_grown _ _ _ _ G e He)|]. apply andb_prop in H as [H1 H2]. rewrite H1. cbn.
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

(* Every value with a head in [vs] has a head of the key [k] over [n]
   parts: the keys [vs] has are [k] alone, or none. *)
Lemma heads_one vs k n : (forall u h' us, In u vs -> shape_of L u = HeadOver h' us -> head_key L h' = k /\ length us = n) ->
  (exists v h ps, In v vs /\ shape_of L v = HeadOver h ps) -> heads_in L vs = [(k, n)].
Proof.
  intros All Ex. unfold heads_in.
  set (F := fun acc v => match shape_of L v with
                         | HeadOver h0 ps => let k0 := head_key L h0 in
                                             if existsb (fun e => head_eqb (fst e) k0 && Nat.eqb (snd e) (length ps)) acc
                                             then acc else acc ++ [(k0, length ps)]
                         | _ => acc end).
  assert (G : forall l acc, incl l vs -> (acc = [] \/ acc = [(k, n)]) ->
            (fold_left F l acc = [(k, n)] \/ (fold_left F l acc = [] /\ acc = [] /\ forall u, In u l -> forall h' ps, shape_of L u <> HeadOver h' ps))).
  { induction l as [|u l IH]; intros acc I Hacc; cbn.
    - destruct Hacc as [-> | ->]; [right; repeat split; intros u0 Hu0; destruct Hu0|now left].
    - assert (Step : F acc u = [] /\ acc = [] /\ (forall h' ps, shape_of L u <> HeadOver h' ps) \/ F acc u = [(k, n)]).
      { unfold F. destruct (shape_of L u) as [x|h0 ps| |] eqn:Su; try (destruct Hacc as [-> | ->]; [left; repeat split; discriminate|now right]).
        destruct (All u h0 ps (I u (or_introl eq_refl)) Su) as [Hk Hn]. cbv zeta. rewrite Hk.
        destruct Hacc as [-> | ->]; cbn; right; [now rewrite Hn|now rewrite head_eqb_refl, Hn, Nat.eqb_refl]. }
      assert (I' : incl l vs) by (intros z Hz; apply I; now right).
      destruct Step as [(E & -> & Nu)|E].
      + destruct (IH (F [] u) I' (or_introl E)) as [H|(H & H1 & H2)]; [now left|right].
        repeat split; [exact H|]. intros z [<- | Hz]; [exact Nu|now apply H2].
      + destruct (IH (F acc u) I' (or_intror E)) as [H|(_ & H1 & _)]; [now left|rewrite E in H1; discriminate]. }
  destruct (G vs [] (incl_refl _) (or_introl eq_refl)) as [H|(_ & _ & H)]; [exact H|].
  destruct Ex as (v & h & ps & Hv & Sv). exfalso. exact (H v Hv h ps Sv).
Qed.

(* So the canonical member is a value of that key. *)
Lemma canonical_head vs k n v h ps : (forall u h' us, In u vs -> shape_of L u = HeadOver h' us -> head_key L h' = k /\ length us = n) ->
  In v vs -> shape_of L v = HeadOver h ps ->
  exists x hx xs, canonical L vs = Some x /\ In x vs /\ shape_of L x = HeadOver hx xs /\ head_key L hx = k /\ length xs = n.
Proof.
  intros All Hv Sv. unfold canonical, the_head.
  rewrite (heads_one vs k n All (ex_intro _ v (ex_intro _ h (ex_intro _ ps (conj Hv Sv))))).
  destruct (least_by (value_before L) (filter (has_head L k) vs)) as [x|] eqn:E.
  - pose proof (least_by_in _ _ _ E) as Hx. apply filter_In in Hx as [Hx Hh]. unfold has_head in Hh.
    destruct (shape_of L x) as [|h0 xs| |] eqn:Sx; try discriminate. apply head_eqb_true in Hh.
    exists x, h0, xs. destruct (All x h0 xs Hx Sx) as [Hk Hn]. repeat split; assumption.
  - exfalso. assert (In v (filter (has_head L k) vs)) as Hf
      by (apply filter_In; split; [exact Hv|unfold has_head; rewrite Sv; destruct (All v h ps Hv Sv) as [<- _]; apply head_eqb_refl]).
    destruct (filter (has_head L k) vs); [contradiction|discriminate].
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

(* ------------------------------------------------------------ lists *)

Lemma values_in_iff l u : In u (values_in L l) <-> In u l /\ (forall x, shape_of L u <> IsHole x).
Proof.
  unfold values_in. rewrite filter_In. split.
  - intros [H S]. split; [exact H|]. intros x E. rewrite E in S. discriminate.
  - intros [H S]. split; [exact H|]. destruct (shape_of L u) eqn:E; try reflexivity. exfalso; exact (S _ eq_refl).
Qed.

Lemma head_not_hole u h ps : shape_of L u = HeadOver h ps -> forall x, shape_of L u <> IsHole x.
Proof. intros E x E'. rewrite E in E'. discriminate. Qed.

Lemma nth_combine {X Y} (xs : list X) (ys : list Y) i x y :
  nth_error xs i = Some x -> nth_error ys i = Some y -> In (x, y) (combine xs ys).
Proof.
  revert ys i; induction xs as [|x0 xs IH]; intros ys i Hx Hy; [destruct i; discriminate|].
  destruct ys as [|y0 ys]; [destruct i; discriminate|]. destruct i as [|i]; cbn in *.
  - injection Hx as ->; injection Hy as ->. now left.
  - right. exact (IH ys i Hx Hy).
Qed.

Lemma nth_some {X Y} (xs : list X) (ys : list Y) i x : length xs = length ys -> nth_error xs i = Some x -> exists y, nth_error ys i = Some y.
Proof.
  intros E H. destruct (nth_error ys i) as [y|] eqn:Hy; [now exists y|].
  apply nth_error_None in Hy. assert (i < length xs) by (apply nth_error_Some; congruence). lia.
Qed.

(* ------------------------------------------------------------ one equality added to a layer *)

Lemma flat_map_same {X Y} (f g : X -> list Y) l : (forall x, In x l -> f x = g x) -> flat_map f l = flat_map g l.
Proof. induction l as [|x l IH]; intros H; cbn; [reflexivity|]. rewrite (H x (or_introl eq_refl)), IH; [reflexivity|]. intros; apply H; now right. Qed.

Lemma find_add s g e j : find_group (add_equation s g e) j =
  match find_group s g with
  | Some hh => if same_path j g then Some (with_equations hh (e :: equations hh)) else find_group s j
  | None => find_group s j
  end.
Proof.
  unfold add_equation. destruct (find_group s g) as [hh|] eqn:F.
  - exact (find_group_edit s g (fun h => with_equations h (e :: equations h)) hh j F (fun _ => eq_refl)).
  - unfold edit_group. now rewrite F.
Qed.

Lemma layer_add s g e j e' : In e' (layer_equations (add_equation s g e) j) -> In e' (layer_equations s j) \/ e' = e.
Proof.
  unfold layer_equations. rewrite find_add. destruct (find_group s g) as [hh|] eqn:F; [|now left].
  destruct (same_path j g) eqn:J; [|now left]. apply same_path_eq in J as ->. rewrite F. cbn.
  intros [<- | H]; [now right|now left].
Qed.

Lemma layer_add_other s g e j : same_path j g = false -> layer_equations (add_equation s g e) j = layer_equations s j.
Proof.
  intros J. unfold layer_equations. rewrite find_add. destruct (find_group s g); [rewrite J|]; reflexivity.
Qed.

Lemma posted_add s g e j : posted_of (add_equation s g e) j = posted_of s j.
Proof.
  unfold posted_of. rewrite find_add. destruct (find_group s g) as [hh|] eqn:F; [|reflexivity].
  destruct (same_path j g) eqn:J; [|reflexivity]. apply same_path_eq in J as ->. now rewrite F.
Qed.

Lemma add_grown s g e : names_apart s -> grown (fun _ => True) s (add_equation s g e).
Proof. intros D. now apply add_equation_grown. Qed.

Lemma store_add s g e k e' : names_apart s -> In e' (store_at (add_equation s g e) k) -> In e' (store_at s k) \/ e' = e.
Proof.
  intros D. unfold store_at. rewrite (chain_grown _ _ _ (proj1 (add_grown s g e D))).
  intros H. apply in_flat_map in H as (y & Hy & H). destruct (layer_add _ _ _ _ _ H) as [H'|H']; [|now right].
  left. apply in_flat_map. now exists y.
Qed.

Lemma store_add_absent s g e k : names_apart s -> ~ In g (chain s k) -> store_at (add_equation s g e) k = store_at s k.
Proof.
  intros D N. unfold store_at. rewrite (chain_grown _ _ _ (proj1 (add_grown s g e D))).
  apply flat_map_same. intros y Hy. apply layer_add_other.
  destruct (same_path y g) eqn:J; [apply same_path_eq in J as ->; contradiction|reflexivity].
Qed.

(* A class of [k]'s view once [a = b] is added in [g]: as it was, or, where
   [g] is on [k]'s chain, joined through the two sides. *)
Lemma class_added s g a b f br k v w : names_apart s ->
  same_class (add_equation s g (Equality a b f br)) k v w = true ->
  same_class s k v w = true \/
  (In g (chain s k) /\ ((same_class s k v a = true /\ same_class s k b w = true) \/
                        (same_class s k v b = true /\ same_class s k a w = true))).
Proof.
  intros D C. destruct (in_dec (list_eq_dec Nat.eq_dec) g (chain s k)) as [Hg|Hg].
  - rewrite in_class_same in C. unfold class_of in C. rewrite class_iff in C.
    destruct (connected_added (store_at s k) (store_at (add_equation s g (Equality a b f br)) k) (Equality a b f br)
                (fun e He => store_add s g _ k e D He) v w C) as [H|[[H1 H2]|[H1 H2]]];
      [left|right; split; [exact Hg|left]|right; split; [exact Hg|right]];
      repeat split; apply in_class_same; unfold class_of; apply class_iff; assumption.
  - left. unfold same_class, class_of in *. now rewrite (store_add_absent s g _ k D Hg) in C.
Qed.

(* ------------------------------------------------------------ the meetings a tell owes *)

Definition absorbed_by (s : state) (a b : value) (h : list nat) : bool :=
  marked_as s h is_unequal (OfValue a) || marked_as s h is_unequal (OfValue b).

(* The meeting of two classes in [k]'s view: the parts of their canonical
   members, where the two have one head over as many parts. *)
Definition owed_meeting (k : list nat) (c1 c2 : list value) : pending :=
  match canonical L (values_in L c1), canonical L (values_in L c2) with
  | Some x, Some y => match taken_apart L x y with Some pairs => map (fun e => (k, fst e, snd e)) pairs | None => [] end
  | _, _ => []
  end.

(* What the tell of [a = b] in [g] owes in [g]'s view, and in each group
   inside it, as `equate` reads them. *)
Definition owed_at_tell (s : state) g (a b : value) : pending :=
  if same_class s g a b || absorbed_by s a b g then [] else owed_meeting g (class_of s g a) (class_of s g b).

Definition owed_inside (s s1 : state) g (a b : value) (h : group) : pending :=
  if strictly s1 (gid h) g && negb (same_class s (gid h) a b) && negb (absorbed_by s a b (gid h))
     && (holds_more L s (gid h) (class_of s g a) a || holds_more L s (gid h) (class_of s g b) b)
  then owed_meeting (gid h) (class_of s (gid h) a) (class_of s (gid h) b) else [].

Lemma nested_grown ok s r : Forall2 (group_grown ok) (groups s) (groups r) -> nested s -> nested r.
Proof. intros G N k j. rewrite !(chain_grown _ _ _ G). apply N. Qed.

Lemma failed_down ok s r k : Forall2 (group_grown ok) (groups s) (groups r) -> failed_at r k = false -> failed_at s k = false.
Proof. intros G F. destruct (failed_at s k) eqn:E; [rewrite (failed_at_grown _ _ _ G _ E) in F|]; congruence. Qed.

Lemma marked_down ok s r k kind x : Forall2 (group_grown ok) (groups s) (groups r) ->
  marked_as r k kind x = false -> marked_as s k kind x = false.
Proof. intros G F. destruct (marked_as s k kind x) eqn:E; [rewrite (marked_as_grown _ _ _ _ _ _ G E) in F|]; congruence. Qed.

Lemma one_shape_down ok s r k v v' h n : Forall2 (group_grown ok) (groups s) (groups r) ->
  same_class r k v v' = true -> one_shape r k v h n -> one_shape s k v' h n.
Proof.
  intros G C O u h' us Hu Su. apply (O u h' us); [|exact Su]. apply in_class_same.
  apply (same_class_trans _ _ _ v'); [exact C|]. apply (same_class_grown _ _ _ G). now apply in_class_same.
Qed.

Lemma one_shape_class s k v v' h n : same_class s k v v' = true -> one_shape s k v h n -> one_shape s k v' h n.
Proof.
  intros C O u h' us Hu Su. apply (O u h' us); [|exact Su]. apply in_class_same.
  apply (same_class_trans _ _ _ v'); [exact C|now apply in_class_same].
Qed.

(* What [s] owed, with the tell's own meeting, [r] owes no more of it. *)
Lemma lift ok s r k g a b Q Q' x y : Forall2 (group_grown ok) (groups s) (groups r) -> nested r ->
  same_class r g a b = true -> incl Q Q' -> joined s k ((g, a, b) :: Q) x y -> joined r k Q' x y.
Proof.
  intros G N C I H. apply (joined_incl _ _ Q); [exact I|].
  apply (joined_discharge _ _ [(g, a, b)]); [exact N| |exact (joined_grown _ _ _ _ _ _ _ G H)].
  intros j a' b' [E|[]]. injection E as -> -> ->. exact C.
Qed.

Lemma parts_joined_sym s k Q v w : parts_joined s k Q w v -> parts_joined s k Q v w.
Proof.
  intros H h h' ps qs Sv Sw Hk Hl i p q Hp Hq. apply joined_sym. exact (H h' h qs ps Sw Sv (eq_sym Hk) (eq_sym Hl) i q p Hq Hp).
Qed.

Lemma parts_joined_map s r k Q Q' v w : (forall x y, joined s k Q x y -> joined r k Q' x y) ->
  parts_joined s k Q v w -> parts_joined r k Q' v w.
Proof. intros I H h h' ps qs Sv Sw Hk Hl i p q Hp Hq. apply I. exact (H h h' ps qs Sv Sw Hk Hl i p q Hp Hq). Qed.

Lemma holds_more_false s k c v u : holds_more L s k c v = false -> In u (values_in L (class_of s k v)) -> In u c.
Proof.
  unfold holds_more. intros H Hu. destruct (existsb (value_eqb u) c) eqn:E.
  - apply existsb_exists in E as (x & Hx & Ex). apply value_eqb_true in Ex. now subst.
  - assert (T : existsb (fun u0 => negb (existsb (value_eqb u0) c)) (values_in L (class_of s k v)) = true)
      by (apply existsb_exists; exists u; split; [exact Hu|now rewrite E]).
    congruence.
Qed.

Section Tell.
Variables (s : state) (g : list nat) (a b : value) (f : list source) (br : bool) (Q Qp : pending).
Let s1 := add_equation s g (Equality a b f br).
Let Q' := Q ++ owed_at_tell s g a b ++ flat_map (owed_inside s s1 g a b) (groups s1).
Hypothesis D : names_apart s.
Hypothesis N : nested s.
Hypothesis Hg : In g (map gid (groups s)).
Hypothesis M : met2 s ((g, a, b) :: Q) ((g, a, b) :: Qp).

Let G : Forall2 (group_grown (fun _ => True)) (groups s) (groups s1) := proj1 (add_grown s g _ D).
Let N1 : nested s1 := nested_grown _ _ _ G N.

Lemma tell_joins : same_class s1 g a b = true.
Proof.
  apply (added_joins s g (Equality a b f br)). apply in_map_iff in Hg as (h & E & Hh).
  intros F. unfold find_group in F. apply (find_none _ _ F) in Hh. rewrite E, same_path_refl in Hh. discriminate.
Qed.

Lemma lifted_to Q0 Q1 k x y : incl Q0 Q1 -> joined s k ((g, a, b) :: Q0) x y -> joined s1 k Q1 x y.
Proof. intros I. exact (lift _ s s1 k g a b Q0 Q1 x y G N1 tell_joins I). Qed.

Lemma lifted k x y : joined s k ((g, a, b) :: Q) x y -> joined s1 k Q' x y.
Proof. apply lifted_to. apply incl_appl, incl_refl. Qed.

(* Two values of one key over [n] parts, one in [a]'s class and one in
   [b]'s in [k]'s view, where the view [j] on [k]'s chain owes the meeting
   of its two classes, each of which holds a value of that key. *)
Lemma via_owed k j v w hv hw kk n vs ws :
  In k (map gid (groups s)) -> In g (chain s k) -> In j (chain s k) ->
  incl (owed_meeting j (class_of s j a) (class_of s j b)) Q' ->
  failed_at s k = false -> marked s1 k (OfValue v) = false -> one_shape s1 k v kk n ->
  same_class s k a v = true -> same_class s k b w = true ->
  shape_of L v = HeadOver hv vs -> shape_of L w = HeadOver hw ws -> length vs = n ->
  (exists v' h' vs', In v' (values_in L (class_of s j a)) /\ shape_of L v' = HeadOver h' vs') ->
  (exists w' h' ws', In w' (values_in L (class_of s j b)) /\ shape_of L w' = HeadOver h' ws') ->
  forall i p q, nth_error vs i = Some p -> nth_error ws i = Some q -> joined s1 k Q' p q.
Proof.
  intros Hk Hgk Hj Io F Mk O Av Bw Sv Sw Lv (v' & hv' & vs' & Hv' & Sv') (w' & hw' & ws' & Hw' & Sw') i p q Hp Hq.
  assert (Ab : same_class s1 k a b = true)
    by (apply (same_class_nested s1 k g); [exact N1|rewrite (chain_grown _ _ _ G); exact Hgk|exact tell_joins]).
  assert (Va : same_class s1 k v a = true) by (apply same_class_sym, (same_class_grown _ _ _ G), Av).
  assert (Vb : same_class s1 k v b = true) by (eapply same_class_trans; [exact Va|exact Ab]).
  assert (Vw : same_class s1 k v w = true) by (eapply same_class_trans; [exact Vb|apply (same_class_grown _ _ _ G), Bw]).
  destruct (O v hv vs (proj1 (in_class_same _ _ _ _) (same_class_same _ _ _)) Sv) as [Kv _].
  destruct (O w hw ws (proj1 (in_class_same _ _ _ _) Vw) Sw) as [Kw Lw].
  assert (Shape : forall c u h' us, same_class s1 k v c = true -> In u (values_in L (class_of s j c)) ->
                    shape_of L u = HeadOver h' us -> head_key L h' = kk /\ length us = n).
  { intros c u h' us Hc Hu Su. apply values_in_iff in Hu as [Hu _]. apply (O u h' us); [|exact Su].
    apply in_class_same. apply (same_class_trans _ _ _ c); [exact Hc|].
    apply (same_class_grown _ _ _ G). apply in_class_same. exact (class_nested s k j c u N Hj Hu). }
  destruct (canonical_head _ kk n v' hv' vs' (fun u h' us => Shape a u h' us Va) Hv' Sv') as (x & hx & xs & Cx & Hx & Sx & Kx & Lx).
  destruct (canonical_head _ kk n w' hw' ws' (fun u h' us => Shape b u h' us Vb) Hw' Sw') as (y & hy & ys & Cy & Hy & Sy & Ky & Ly).
  assert (Ax : same_class s k a x = true)
    by (apply in_class_same; apply values_in_iff in Hx as [Hx _]; exact (class_nested s k j a x N Hj Hx)).
  assert (By : same_class s k b y = true)
    by (apply in_class_same; apply values_in_iff in Hy as [Hy _]; exact (class_nested s k j b y N Hj Hy)).
  destruct (nth_some vs xs i p (eq_trans Lv (eq_sym Lx)) Hp) as (px & Hpx).
  destruct (nth_some ws ys i q (eq_trans Lw (eq_sym Ly)) Hq) as (qy & Hqy).
  destruct (M k Hk) as [V _].
  assert (Mk0 : forall u, same_class s1 k v u = true -> marked s k (OfValue u) = false).
  { intros u Cu. unfold marked. apply (marked_down _ s s1 k _ _ G). unfold marked in Mk.
    now rewrite <- (marked_as_class _ _ _ _ _ Cu). }
  assert (Ox : forall u h' (us : list value), same_class s1 k v u = true -> head_key L h' = kk -> length us = n ->
                 one_shape s k u (head_key L h') (length us)).
  { intros u h' us Cu Ku Lu. rewrite Lu, Ku. exact (one_shape_down _ s s1 k v u kk n G Cu O). }
  apply (joined_trans _ _ _ _ px); [|apply (joined_trans _ _ _ _ qy)].
  - apply lifted. refine (V v x hv vs F (Mk0 v (same_class_same _ _ _)) Sv (Ox v hv vs (same_class_same _ _ _) Kv Lv) _ hv hx vs xs Sv Sx _ _ i p px Hp Hpx);
      [exact (same_class_trans _ _ _ _ _ (same_class_sym _ _ _ _ Av) Ax)|congruence|congruence].
  - apply (joined_owed _ _ _ j); [rewrite (chain_grown _ _ _ G); exact Hj|]. apply Io.
    unfold owed_meeting. rewrite Cx, Cy. unfold taken_apart. rewrite Sx, Sy, Kx, Ky, head_eqb_refl, Lx, Ly, Nat.eqb_refl. cbn.
    apply in_map_iff. exists (px, qy). split; [reflexivity|exact (nth_combine _ _ _ _ _ Hpx Hqy)].
  - assert (Vy : same_class s1 k v y = true) by (eapply same_class_trans; [exact Vb|apply (same_class_grown _ _ _ G), By]).
    apply lifted. refine (V y w hy ys F (Mk0 y Vy) Sy (Ox y hy ys Vy Ky Ly) _ hy hw ys ws Sy Sw _ _ i qy q Hqy Hq);
      [exact (same_class_trans _ _ _ _ _ (same_class_sym _ _ _ _ By) Bw)|congruence|congruence].
Qed.

(* Which view owes the meeting: [g]'s, or the view [k] itself where it
   holds more of either class than [g]'s. *)
Lemma cross_case k v w :
  In k (map gid (groups s)) -> In g (chain s k) -> same_class s k a b = false ->
  failed_at s k = false -> marked s1 k (OfValue v) = false -> forall h n, one_shape s1 k v h n ->
  same_class s k a v = true -> same_class s k b w = true -> parts_joined s1 k Q' v w.
Proof.
  intros Hk Hgk Nab F Mk h n O Av Bw h0 h1 vs ws Sv Sw _ _.
  destruct (O v h0 vs (proj1 (in_class_same _ _ _ _) (same_class_same _ _ _)) Sv) as [_ Lv].
  assert (Va : same_class s1 k v a = true) by (apply same_class_sym, (same_class_grown _ _ _ G), Av).
  assert (Ab : same_class s1 k a b = true)
    by (apply (same_class_nested s1 k g); [exact N1|rewrite (chain_grown _ _ _ G); exact Hgk|exact tell_joins]).
  assert (NoMark : forall c, same_class s1 k v c = true -> marked_as s k is_unequal (OfValue c) = false).
  { intros c Hc. destruct (marked_as s k is_unequal (OfValue c)) eqn:E; [|reflexivity]. exfalso.
    pose proof (marked_of_kind _ _ _ _ (marked_as_grown _ _ _ _ _ _ G E)) as Mc. unfold marked in Mc, Mk.
    rewrite <- (marked_as_class _ _ _ _ _ Hc) in Mc. congruence. }
  assert (Ak : absorbed_by s a b k = false)
    by (unfold absorbed_by; rewrite (NoMark a Va), (NoMark b (same_class_trans _ _ _ _ _ Va Ab)); reflexivity).
  assert (Ag : absorbed_by s a b g = false).
  { destruct (absorbed_by s a b g) eqn:E; [|reflexivity]. unfold absorbed_by in E, Ak.
    apply orb_true_iff in E as [E|E]; apply (marked_as_nested s k g _ _ N Hgk) in E; rewrite E in Ak;
      [discriminate|now rewrite orb_true_r in Ak]. }
  assert (Sg : same_class s g a b = false).
  { destruct (same_class s g a b) eqn:E; [|reflexivity]. rewrite (same_class_nested s k g a b N Hgk E) in Nab. discriminate. }
  assert (Tell : owed_at_tell s g a b = owed_meeting g (class_of s g a) (class_of s g b))
    by (unfold owed_at_tell; now rewrite Sg, Ag).
  assert (Hv : In v (values_in L (class_of s k a))) by (apply values_in_iff; split; [now apply in_class_same|exact (head_not_hole _ _ _ Sv)]).
  assert (Hw : In w (values_in L (class_of s k b))) by (apply values_in_iff; split; [now apply in_class_same|exact (head_not_hole _ _ _ Sw)]).
  assert (OwedG : incl (owed_meeting g (class_of s g a) (class_of s g b)) Q')
    by (rewrite <- Tell; unfold Q'; intros e He; apply in_or_app; right; apply in_or_app; now left).
  destruct (same_path k g) eqn:Kg.
  - apply same_path_eq in Kg; subst k.
    exact (via_owed g g v w h0 h1 h n vs ws Hk Hgk Hgk OwedG F Mk O Av Bw Sv Sw Lv
                    (ex_intro _ v (ex_intro _ h0 (ex_intro _ vs (conj Hv Sv)))) (ex_intro _ w (ex_intro _ h1 (ex_intro _ ws (conj Hw Sw))))).
  - destruct (holds_more L s k (class_of s g a) a || holds_more L s k (class_of s g b) b) eqn:Hm.
    + (* [k] holds more: it owes the meeting itself *)
      assert (Hk1 : In k (map gid (groups s1))) by (rewrite (gids_grown _ _ _ G); exact Hk).
      apply in_map_iff in Hk1 as (hk & Ek & Hhk).
      assert (Ins : incl (owed_meeting k (class_of s k a) (class_of s k b)) Q').
      { intros e He. unfold Q'. apply in_or_app; right; apply in_or_app; right. apply in_flat_map. exists hk.
        split; [exact Hhk|]. unfold owed_inside. rewrite Ek.
        assert (W : within s1 k g = true)
          by (unfold within; apply existsb_exists; exists g; split; [rewrite (chain_grown _ _ _ G); exact Hgk|apply same_path_refl]).
        assert (St : strictly s1 k g = true) by (unfold strictly; rewrite W, Kg; reflexivity).
        rewrite St, Nab, Ak, Hm. exact He. }
      exact (via_owed k k v w h0 h1 h n vs ws Hk Hgk (chain_has s k) Ins F Mk O Av Bw Sv Sw Lv
                      (ex_intro _ v (ex_intro _ h0 (ex_intro _ vs (conj Hv Sv)))) (ex_intro _ w (ex_intro _ h1 (ex_intro _ ws (conj Hw Sw))))).
    + (* [k] holds no value of either class that [g]'s lacks *)
      apply orb_false_iff in Hm as [Ha' Hb'].
      assert (Hv' : In v (values_in L (class_of s g a)))
        by (apply values_in_iff; split; [exact (holds_more_false _ _ _ _ _ Ha' Hv)|exact (head_not_hole _ _ _ Sv)]).
      assert (Hw' : In w (values_in L (class_of s g b)))
        by (apply values_in_iff; split; [exact (holds_more_false _ _ _ _ _ Hb' Hw)|exact (head_not_hole _ _ _ Sw)]).
      exact (via_owed k g v w h0 h1 h n vs ws Hk Hgk Hgk OwedG F Mk O Av Bw Sv Sw Lv
                      (ex_intro _ v (ex_intro _ h0 (ex_intro _ vs (conj Hv' Sv)))) (ex_intro _ w (ex_intro _ h1 (ex_intro _ ws (conj Hw' Sw))))).
Qed.

(* Once the tell has added [a = b], each view is met up to the meetings
   the tell takes next. *)
Lemma tell_owes : met2 s1 Q' Qp.
Proof.
  intros k Hk. rewrite (gids_grown _ _ _ G) in Hk. destruct (M k Hk) as [V P]. split.
  - intros v w h ps F Mk Sv O C. apply (failed_down _ _ _ _ G) in F.
    assert (Was : same_class s k v w = true -> parts_joined s1 k Q' v w).
    { intros Cs. apply (parts_joined_map s s1 k ((g, a, b) :: Q)); [intros; now apply lifted|].
      apply (V v w h ps F); [|exact Sv|exact (one_shape_down _ s s1 k v v _ _ G (same_class_same _ _ _) O)|exact Cs].
      unfold marked in *. exact (marked_down _ _ _ _ _ _ G Mk). }
    destruct (class_added s g a b f br k v w D C) as [Cs|(Hgk & [[Va Bw]|[Vb Aw]])]; [exact (Was Cs)| |].
    + destruct (same_class s k a b) eqn:Nab; [apply Was; eapply same_class_trans; [exact Va|]; eapply same_class_trans; eassumption|].
      exact (cross_case k v w Hk Hgk Nab F Mk (head_key L h) (length ps) O (same_class_sym _ _ _ _ Va) Bw).
    + destruct (same_class s k a b) eqn:Nab.
      { apply Was. eapply same_class_trans; [exact Vb|]. eapply same_class_trans; [apply same_class_sym, Nab|exact Aw]. }
      apply parts_joined_sym.
      assert (Mw : marked s1 k (OfValue w) = false) by (unfold marked in *; now rewrite <- (marked_as_class _ _ _ _ _ C)).
      exact (cross_case k w v Hk Hgk Nab F Mw (head_key L h) (length ps) (one_shape_class _ _ _ _ _ _ C O) Aw (same_class_sym _ _ _ _ Vb)).
  - intros j x y Hj Hp. unfold s1 in Hp. rewrite posted_add in Hp. rewrite (chain_grown _ _ _ G) in Hj.
    apply (parts_joined_map s s1 k ((g, a, b) :: Qp)); [intros; now apply (lifted_to Qp)|]. exact (P j x y Hj Hp).
Qed.
End Tell.

(* ------------------------------------------------------------ steps that leave the classes as they are *)

(* [r] reads every layer as [s] does, and keeps each failure and conflict
   [s] kept. *)
Definition alike_layers (s r : state) : Prop :=
  map gid (groups r) = map gid (groups s) /\ (forall k, chain r k = chain s k) /\
  (forall j, layer_equations r j = layer_equations s j) /\ (forall k, failed_at s k = true -> failed_at r k = true) /\
  (forall k, incl (entries_around s k) (entries_around r k)).

Lemma store_alike s r k : alike_layers s r -> store_at r k = store_at s k.
Proof.
  intros (_ & C & E & _). unfold store_at. rewrite C. apply flat_map_same. intros y _. apply E.
Qed.

Lemma same_class_alike s r k x y : alike_layers s r -> same_class r k x y = same_class s k x y.
Proof. intros A. unfold same_class, class_of. now rewrite (store_alike _ _ _ A). Qed.

Lemma class_of_alike s r k v : alike_layers s r -> class_of r k v = class_of s k v.
Proof. intros A. unfold class_of. now rewrite (store_alike _ _ _ A). Qed.

Lemma marked_as_alike s r k kind x : alike_layers s r -> marked_as s k kind x = true -> marked_as r k kind x = true.
Proof.
  intros A. unfold marked_as. rewrite !existsb_exists. intros (e & He & H). exists e.
  split; [exact (proj2 (proj2 (proj2 (proj2 A))) k e He)|].
  destruct (snd e) as [y|]; [|exact H]. rewrite <- H. f_equal. destruct x, y; unfold same_subject; try reflexivity.
  now rewrite (same_class_alike _ _ _ _ _ A).
Qed.

Lemma joined_alike s r k Q x y : alike_layers s r -> joined s k Q x y -> joined r k Q x y.
Proof.
  intros A. apply joined_by; [|apply rst_refl|apply rst_sym|apply rst_trans].
  intros a b [H|(j & Hj & Hq)]; [apply joined_step; now rewrite (same_class_alike _ _ _ _ _ A)|].
  eapply joined_owed; [rewrite (proj1 (proj2 A)); exact Hj|exact Hq].
Qed.

Lemma view_met_alike s r k Q : alike_layers s r -> view_met s k Q -> view_met r k Q.
Proof.
  intros A V v w h ps F Mk Sv O C. apply (parts_joined_map s r k Q); [intros x0 y0 H0; exact (joined_alike _ _ _ _ _ _ A H0)|].
  apply (V v w h ps).
  - destruct (failed_at s k) eqn:E; [|reflexivity]. now rewrite (proj1 (proj2 (proj2 (proj2 A))) k E) in F.
  - unfold marked in *. destruct (marked_as s k _ _) eqn:E; [|reflexivity]. now rewrite (marked_as_alike _ _ _ _ _ A E) in Mk.
  - exact Sv.
  - intros u h' us Hu Su. apply (O u h' us); [now rewrite (class_of_alike _ _ _ _ A)|exact Su].
  - now rewrite <- (same_class_alike _ _ _ _ _ A).
Qed.

Lemma nested_alike s r : alike_layers s r -> nested s -> nested r.
Proof. intros A N k j. rewrite !(proj1 (proj2 A)). apply N. Qed.

(* A step that leaves the classes and adds posts whose parts are joined. *)
Lemma met2_alike s r Qv Qp : alike_layers s r ->
  (forall j act, In act (posted_of r j) -> In act (posted_of s j) \/
     (forall x y, act = Equated x y -> forall k, In k (map gid (groups s)) -> In j (chain s k) -> parts_joined s k Qp x y)) ->
  met2 s Qv Qp -> met2 r Qv Qp.
Proof.
  intros A Pn M k Hk. rewrite (proj1 A) in Hk. destruct (M k Hk) as [V P]. split; [exact (view_met_alike _ _ _ _ A V)|].
  intros j x y Hj Hp. rewrite (proj1 (proj2 A)) in Hj. apply (parts_joined_map s r k Qp); [intros x0 y0 H0; exact (joined_alike _ _ _ _ _ _ A H0)|].
  destruct (Pn j _ Hp) as [H|H]; [exact (P j x y Hj H)|exact (H x y eq_refl k Hk Hj)].
Qed.

Lemma find_posting s g act j : find_group (posting s g act) j =
  match find_group s g with
  | Some hh => if same_path j g then Some (with_posted hh (act :: posted hh)) else find_group s j
  | None => find_group s j
  end.
Proof.
  unfold posting. destruct (find_group s g) as [hh|] eqn:F.
  - exact (find_group_edit s g (fun h => with_posted h (act :: posted h)) hh j F (fun _ => eq_refl)).
  - unfold edit_group. now rewrite F.
Qed.

Lemma posting_alike s g act : names_apart s -> alike_layers s (posting s g act).
Proof.
  intros D. pose proof (proj1 (posting_grown (fun _ => True) s g act D)) as G.
  assert (Same : forall j, match find_group (posting s g act) j with Some h => (equations h, main h, met_here h) | None => ([], None, []) end =
                         match find_group s j with Some h => (equations h, main h, met_here h) | None => ([], None, []) end).
  { intros j. rewrite find_posting. destruct (find_group s g) as [hh|] eqn:F; [|reflexivity].
    destruct (same_path j g) eqn:J; [|reflexivity]. apply same_path_eq in J as ->. now rewrite F. }
  repeat split.
  - exact (gids_grown _ _ _ G).
  - intros k. exact (chain_grown _ _ _ G k).
  - intros j. unfold layer_equations. specialize (Same j).
    destruct (find_group (posting s g act) j), (find_group s j); congruence.
  - intros k. unfold failed_at. rewrite (chain_grown _ _ _ G). intros E; rewrite <- E. apply existsb_ext. intros x. specialize (Same x).
    unfold is_failed. destruct (find_group (posting s g act) x), (find_group s x);
      apply (f_equal (fun t => snd (fst t))) in Same; cbn in Same; first [rewrite Same | rewrite <- Same | idtac]; reflexivity.
  - intros k. unfold entries_around. rewrite (chain_grown _ _ _ G).
    replace (flat_map (fun h => match find_group (posting s g act) h with Some k0 => met_here k0 | None => [] end) (chain s k))
      with (flat_map (fun h => match find_group s h with Some k0 => met_here k0 | None => [] end) (chain s k)); [apply incl_refl|].
    apply flat_map_same. intros x _. specialize (Same x).
    destruct (find_group (posting s g act) x), (find_group s x); congruence.
Qed.

Lemma posted_posting s g act j a' : In a' (posted_of (posting s g act) j) -> In a' (posted_of s j) \/ (a' = act /\ j = g).
Proof.
  unfold posted_of. rewrite find_posting. destruct (find_group s g) as [hh|] eqn:F; [|now left].
  destruct (same_path j g) eqn:J; [|now left]. apply same_path_eq in J as ->. rewrite F. cbn.
  intros [<- | H]; [now right|now left].
Qed.

Lemma tasks_alike s ts : alike_layers s (with_tasks s ts).
Proof.
  assert (E : groups (with_tasks s ts) = groups s) by reflexivity.
  split; [reflexivity|]. split; [intros k; exact (chain_groups _ _ k E)|]. split; [intros j; reflexivity|]. split.
  - intros k F. unfold failed_at in *. rewrite (chain_groups _ _ _ E). exact F.
  - intros k. unfold entries_around. rewrite (chain_groups _ _ _ E). apply incl_refl.
Qed.

Lemma alike_trans s r t : alike_layers s r -> alike_layers r t -> alike_layers s t.
Proof.
  intros (A1 & B1 & C1 & D1 & E1) (A2 & B2 & C2 & D2 & E2). repeat split; intros; try congruence; [auto|].
  eapply incl_tran; [apply E1|apply E2].
Qed.

(* ------------------------------------------------------------ taking apart *)

Lemma taken_apart_heads x y hx hy xs ys : shape_of L x = HeadOver hx xs -> shape_of L y = HeadOver hy ys ->
  head_key L hx = head_key L hy -> length xs = length ys -> taken_apart L x y = Some (combine xs ys).
Proof. intros Sx Sy K E. unfold taken_apart. now rewrite Sx, Sy, K, head_eqb_refl, E, Nat.eqb_refl. Qed.

Lemma taken_apart_some x y pairs : taken_apart L x y = Some pairs ->
  exists hx hy xs ys, shape_of L x = HeadOver hx xs /\ shape_of L y = HeadOver hy ys /\ head_key L hx = head_key L hy /\
    length xs = length ys /\ pairs = combine xs ys.
Proof.
  unfold taken_apart. destruct (shape_of L x) as [|h xs| |], (shape_of L y) as [|k ys| |]; try discriminate.
  destruct (head_eqb (head_key L h) (head_key L k) && Nat.eqb (length xs) (length ys)) eqn:E; [|discriminate].
  apply andb_prop in E as [E1 E2]. apply head_eqb_true in E1. apply Nat.eqb_eq in E2.
  intros H. injection H as <-. now exists h, k, xs, ys.
Qed.

Lemma oriented_cases x y : oriented L x y = (x, y) \/ oriented L x y = (y, x).
Proof. unfold oriented. destruct (value_before L y x); auto. Qed.

Lemma in_combine_nth {X Y} (xs : list X) (ys : list Y) p q : In (p, q) (combine xs ys) ->
  exists i, nth_error xs i = Some p /\ nth_error ys i = Some q.
Proof.
  revert ys; induction xs as [|x xs IH]; intros [|y ys] H; cbn in H; try contradiction.
  destruct H as [E|H]; [injection E as -> ->; now exists 0|]. destruct (IH ys H) as (i & Hi). now exists (S i).
Qed.

(* The meeting of two values owed in [k]'s view. *)
Definition owed_pair (k : list nat) (x y : value) : pending :=
  match taken_apart L x y with Some pairs => map (fun e => (k, fst e, snd e)) pairs | None => [] end.

Lemma owed_meeting_pair k c1 c2 : owed_meeting k c1 c2 =
  match canonical L (values_in L c1), canonical L (values_in L c2) with Some x, Some y => owed_pair k x y | _, _ => [] end.
Proof. reflexivity. Qed.

(* A pair posted whose parts the meetings owe. *)
Lemma posted_pair_joined s k Q x y j : In j (chain s k) -> incl (owed_pair j x y) Q -> parts_joined s k Q x y.
Proof.
  intros Hj I h h' ps qs Sx Sy Hk Hl i p q Hp Hq. apply (joined_owed _ _ _ j); [exact Hj|]. apply I.
  unfold owed_pair. rewrite (taken_apart_heads x y h h' ps qs Sx Sy Hk Hl). apply in_map_iff.
  exists (p, q). split; [reflexivity|exact (nth_combine _ _ _ _ _ Hp Hq)].
Qed.

(* No pair two values of one key over as many parts make. *)
Lemma posted_unapart s k Q x y : taken_apart L x y = None -> parts_joined s k Q x y.
Proof. intros T h h' ps qs Sx Sy Hk Hl. rewrite (taken_apart_heads x y h h' ps qs Sx Sy Hk Hl) in T. discriminate. Qed.

Lemma canonical_in vs x : canonical L vs = Some x -> In x vs.
Proof.
  unfold canonical. destruct (the_head L vs) as [[h n]|]; intros E.
  - apply least_by_in in E. now apply filter_In in E.
  - now apply least_by_in in E.
Qed.

(* ------------------------------------------------------------ the values a tell can reach *)

Section Reach.
Variable U : list value.

(* Every equality of every layer is between values of [U]. *)
Definition store_in (s : state) : Prop :=
  forall hh e, In hh (groups s) -> In e (equations hh) -> In (one e) U /\ In (other e) U.

Definition fit (s : state) : Prop := names_apart s /\ nested s /\ store_in s.

Lemma class_in_U s k v u : store_in s -> In v U -> In u (class_of s k v) -> In u U.
Proof.
  intros S Hv Hu. unfold class_of in Hu. apply class_iff in Hu.
  assert (Edge : forall x y, In (x, y) (pairs (store_at s k)) -> In x U /\ In y U).
  { intros x y H. apply in_map_iff in H as (e & E & He). injection E as <- <-.
    unfold store_at in He. apply in_flat_map in He as (j & _ & He). unfold layer_equations in He.
    destruct (find_group s j) as [hh|] eqn:F; [|destruct He]. apply find_group_some in F as [Hh _]. exact (S hh e Hh He). }
  revert Hv. induction Hu as [x y [E|E]|x|x y z _ IH1 _ IH2]; intros Hx.
  - exact (proj2 (Edge _ _ E)).
  - exact (proj1 (Edge _ _ E)).
  - exact Hx.
  - exact (IH2 (IH1 Hx)).
Qed.

Lemma store_in_edit s g fe : store_in s ->
  (forall hh, In hh (groups s) -> forall e, In e (equations (fe hh)) -> In e (equations hh) \/ (In (one e) U /\ In (other e) U)) ->
  store_in (edit_group s g fe).
Proof.
  intros S Fe. unfold edit_group. destruct (find_group s g) as [h|] eqn:F; [|exact S].
  apply find_group_some in F as [Hh _]. unfold set_group, with_groups. intros hh e Hhh He. cbn in Hhh.
  apply in_map_iff in Hhh as (x & Ex & Hx). destruct (same_path (gid x) (gid (fe h))); subst hh.
  - destruct (Fe h Hh e He) as [H|H]; [exact (S h e Hh H)|exact H].
  - exact (S x e Hx He).
Qed.

Lemma store_in_add s g a b f br : store_in s -> In a U -> In b U -> store_in (add_equation s g (Equality a b f br)).
Proof.
  intros S Ha Hb. apply store_in_edit; [exact S|]. intros hh _ e [<- | He]; [right; split; assumption|now left].
Qed.

Lemma store_in_posting s g act : store_in s -> store_in (posting s g act).
Proof. intros S. apply store_in_edit; [exact S|]. intros hh _ e He. now left. Qed.

Lemma store_in_tasks s ts : store_in s -> store_in (with_tasks s ts).
Proof. intros S. exact S. Qed.

Lemma fit_alike s r : alike_layers s r -> store_in r -> fit s -> fit r.
Proof.
  intros A S (D & N & _). split; [unfold names_apart; rewrite (proj1 A); exact D|split; [exact (nested_alike _ _ A N)|exact S]].
Qed.

(* ------------------------------------------------------------ the classes left *)

(* Two values one class of [k]'s own layer holds. *)
Definition own_class (s : state) k (x y : value) : bool := existsb (value_eqb y) (class_in (layer_equations s k) x).

Lemma own_class_iff s k x y : own_class s k x y = true <-> In y (class_in (layer_equations s k) x).
Proof. apply (has_in (class_in (layer_equations s k) x) y). Qed.

Lemma own_class_same s k x : own_class s k x x = true.
Proof. apply own_class_iff, class_has. Qed.

Lemma own_class_sym s k x y : own_class s k x y = true -> own_class s k y x = true.
Proof. rewrite !own_class_iff, !class_iff. apply connected_sym. Qed.

Lemma own_class_trans s k x y z : own_class s k x y = true -> own_class s k y z = true -> own_class s k x z = true.
Proof. rewrite !own_class_iff, !class_iff. apply rt_trans. Qed.

Lemma own_class_grown ok s r k x y : Forall2 (group_grown ok) (groups s) (groups r) ->
  own_class s k x y = true -> own_class r k x y = true.
Proof.
  intros G. rewrite !own_class_iff. destruct (layer_equations_grown _ _ _ G k) as (nw & E & _). rewrite E.
  apply classes_grow. intros e He. apply fixpoint.lemmas.Covering.in_class_in, in_or_app. now right.
Qed.

(* A class of [k]'s own layer is one of its view. *)
Lemma own_in_view s k x u : In u (class_in (layer_equations s k) x) -> In u (class_of s k x).
Proof.
  unfold class_of. apply classes_grow. intros e He. apply fixpoint.lemmas.Covering.in_class_in.
  unfold store_at. apply in_flat_map. exists k. split; [apply chain_has|exact He].
Qed.

(* For each group's own layer, how many classes the values of [U] fall
   into: a tell either joins two classes of its group's own layer or
   meets nothing, so each level of meetings lowers it. *)
Definition classes_left (s : state) : nat :=
  list_sum (map (fun k => apart_count (own_class s k) U) (map gid (groups s))).

Lemma lsum_cons (x : nat) l : list_sum (x :: l) = x + list_sum l.
Proof. reflexivity. Qed.

Lemma sum_le (f f' : list nat -> nat) l : (forall k, In k l -> f' k <= f k) -> list_sum (map f' l) <= list_sum (map f l).
Proof.
  induction l as [|k l IH]; intros H; cbn [map]; [cbn; lia|]. rewrite !lsum_cons. pose proof (H k (or_introl eq_refl)).
  assert (list_sum (map f' l) <= list_sum (map f l)) by (apply IH; intros; apply H; now right). lia.
Qed.

Lemma sum_lt (f f' : list nat -> nat) l k0 : (forall k, In k l -> f' k <= f k) -> In k0 l -> f' k0 < f k0 ->
  list_sum (map f' l) < list_sum (map f l).
Proof.
  induction l as [|k l IH]; intros H H0 Lt; [destruct H0|]. cbn [map]. rewrite !lsum_cons. pose proof (H k (or_introl eq_refl)).
  destruct H0 as [<- | H0].
  - assert (list_sum (map f' l) <= list_sum (map f l)) by (apply sum_le; intros; apply H; now right). lia.
  - assert (list_sum (map f' l) < list_sum (map f l)) by (apply IH; [intros; apply H; now right|exact H0|exact Lt]). lia.
Qed.

Lemma classes_left_grown ok s r : Forall2 (group_grown ok) (groups s) (groups r) -> classes_left r <= classes_left s.
Proof.
  intros G. unfold classes_left. rewrite (gids_grown _ _ _ G). apply sum_le. intros k _.
  apply apart_count_mono. intros u v _ _. apply (own_class_grown _ _ _ _ _ _ G).
Qed.

Lemma classes_left_drop ok s r k a b : Forall2 (group_grown ok) (groups s) (groups r) ->
  In k (map gid (groups s)) -> In a U -> In b U -> own_class s k a b = false -> own_class r k a b = true ->
  classes_left r < classes_left s.
Proof.
  intros G Hk Ha Hb Nb J. unfold classes_left. rewrite (gids_grown _ _ _ G). apply (sum_lt _ _ _ k).
  - intros k' _. apply apart_count_mono. intros u v _ _. apply (own_class_grown _ _ _ _ _ _ G).
  - exact Hk.
  - apply (apart_count_drop _ _ U a b); try assumption.
    + apply own_class_same.
    + apply own_class_sym.
    + apply own_class_trans.
    + apply own_class_sym.
    + apply own_class_trans.
    + intros u v _ _. apply (own_class_grown _ _ _ _ _ _ G).
Qed.

Lemma classes_left_alike s r : alike_layers s r -> classes_left r = classes_left s.
Proof.
  intros A. unfold classes_left, own_class. rewrite (proj1 A). apply Nat.le_antisymm; apply sum_le; intros k _; apply apart_count_mono;
    intros u v _ _ H; [rewrite (proj1 (proj2 (proj2 A)))|rewrite (proj1 (proj2 (proj2 A))) in H]; exact H.
Qed.

(* ------------------------------------------------------------ a meeting's step *)

(* What a meeting leaves: grown, fit, no more classes, and met. *)
Definition after (s r : state) (Qv Qp : pending) : Prop :=
  grown (fun _ => True) s r /\ fit r /\ classes_left r <= classes_left s /\ met2 r Qv Qp.

Lemma after_refl s Qv Qp : fit s -> met2 s Qv Qp -> after s s Qv Qp.
Proof. intros F M. split; [apply grown_refl|split; [exact F|split; [lia|exact M]]]. Qed.

(* The equation's run added as a task: the classes are as they were. *)
Lemma alike_with_task r t : alike_layers r (with_tasks r (t :: tasks r)).
Proof.
  repeat split.
  - intros k. now apply chain_groups.
  - intros k H. unfold failed_at in *. rewrite (chain_groups (with_tasks r (t :: tasks r)) r k eq_refl). exact H.
  - intros k. unfold entries_around. rewrite (chain_groups (with_tasks r (t :: tasks r)) r k eq_refl). apply incl_refl.
Qed.

Lemma after_with_task s r Qv Qp t : after s r Qv Qp -> after s (with_tasks r (t :: tasks r)) Qv Qp.
Proof.
  intros (G & F & C & M). pose proof (alike_with_task r t) as A.
  split; [|split; [|split]].
  - eapply grown_trans; [exact G|]. split; [apply Forall2_grown_refl|]. repeat split; try reflexivity. apply incl_tl, incl_refl.
  - apply (fit_alike r _ A); [exact (proj2 (proj2 F))|exact F].
  - rewrite (classes_left_alike _ _ A). exact C.
  - apply (met2_alike r _ _ _ A); [intros j act H; now left|exact M].
Qed.

Lemma after_trans s r t Q1 Q2 Qv Qp : after s r Q1 Q2 -> after r t Qv Qp -> after s t Qv Qp.
Proof.
  intros (G1 & _ & C1 & _) (G2 & F2 & C2 & M2). split; [eapply grown_trans; eassumption|split; [exact F2|split; [lia|exact M2]]].
Qed.

Lemma after_gids s r Qv Qp : after s r Qv Qp -> map gid (groups r) = map gid (groups s).
Proof. intros (G & _). exact (gids_grown _ _ _ (proj1 G)). Qed.

Lemma taken_apart_swap x y : taken_apart L x y = None -> taken_apart L y x = None.
Proof.
  intros T. destruct (taken_apart L y x) as [ps|] eqn:E; [|reflexivity].
  apply taken_apart_some in E as (hy & hx & ys & xs & Sy & Sx & Hk & Hl & _).
  rewrite (taken_apart_heads x y hx hy xs ys Sx Sy (eq_sym Hk) (eq_sym Hl)) in T. discriminate.
Qed.

(* A conflict met edits one group, keeping its layer and what it posted. *)
Lemma met_conflict_edit s g c on : exists f, (forall k, gid (f k) = gid k /\ equations (f k) = equations k /\ posted (f k) = posted k) /\
  met_conflict s g c on = edit_group s (attempt_of s g) f.
Proof.
  unfold met_conflict. destruct (explained s g); cbv zeta; eexists; (split; [|reflexivity]); intros k; try (repeat split; fail).
  destruct (failed_by_keeps (mode_of s) c k) as (G & _ & _ & Q & _ & P & _). now repeat split.
Qed.

Lemma met_conflict_alike s g c on : names_apart s ->
  alike_layers s (met_conflict s g c on) /\ (forall j, posted_of (met_conflict s g c on) j = posted_of s j) /\
  (store_in s -> store_in (met_conflict s g c on)).
Proof.
  intros D. pose proof (proj1 (met_conflict_grown (fun _ => True) s g c on D)) as G.
  destruct (met_conflict_edit s g c on) as (f & Hf & E).
  assert (Find : forall j, match find_group (met_conflict s g c on) j with Some h => (equations h, posted h) | None => ([], []) end =
                          match find_group s j with Some h => (equations h, posted h) | None => ([], []) end).
  { intros j. rewrite E. destruct (find_group s (attempt_of s g)) as [hh|] eqn:F; [|unfold edit_group; now rewrite F].
    rewrite (find_group_edit s _ f hh j F (fun k => proj1 (Hf k))).
    destruct (same_path j (attempt_of s g)) eqn:S; [|reflexivity]. apply same_path_eq in S; subst j. rewrite F.
    now rewrite (proj1 (proj2 (Hf hh))), (proj2 (proj2 (Hf hh))). }
  split; [|split].
  - repeat split.
    + exact (gids_grown _ _ _ G).
    + intros k. exact (chain_grown _ _ _ G k).
    + intros j. unfold layer_equations. specialize (Find j).
      destruct (find_group (met_conflict s g c on) j), (find_group s j); congruence.
    + intros k. exact (failed_at_grown _ _ _ G k).
    + intros k. exact (entries_around_grown _ _ _ _ G).
  - intros j. unfold posted_of. specialize (Find j).
    destruct (find_group (met_conflict s g c on) j), (find_group s j); congruence.
  - intros S. rewrite E. apply store_in_edit; [exact S|]. intros hh _ e He. left. now rewrite <- (proj1 (proj2 (Hf hh))).
Qed.

Lemma equation_task_after s g by_ a b Qv Qp : fit s -> taken_apart L a b = None -> met2 s Qv Qp ->
  after s (equation_task L s g by_ a b) Qv Qp.
Proof.
  intros F T M. pose proof (equation_task_grown L (fun _ => True) s g by_ a b (proj1 F)) as G. revert G.
  unfold equation_task. destruct (oriented L a b) as [x y] eqn:O.
  assert (Txy : taken_apart L x y = None)
    by (destruct (oriented_cases a b) as [E|E]; rewrite O in E; injection E as <- <-; [exact T|exact (taken_apart_swap _ _ T)]).
  destruct (value_eqb x y || posted_here s g (Equated x y)); intros G; [now apply after_refl|].
  set (s0 := posting s g (Equated x y)).
  assert (A0 : alike_layers s s0) by exact (posting_alike s g _ (proj1 F)).
  assert (S0 : store_in s0) by exact (store_in_posting _ _ _ (proj2 (proj2 F))).
  (* the equation posted, as a task or as the conflict it meets at once *)
  assert (Done : forall r, grown (fun _ => True) s r -> alike_layers s0 r -> (forall j, posted_of r j = posted_of s0 j) ->
                   store_in r -> after s r Qv Qp).
  { intros r Gr Ar Pr Sr. assert (A : alike_layers s r) by exact (alike_trans _ _ _ A0 Ar).
    split; [exact Gr|split; [|split]].
    - exact (fit_alike s r A Sr F).
    - rewrite (classes_left_alike _ _ A). lia.
    - apply (met2_alike s r Qv Qp A); [|exact M]. intros j act Hp. rewrite Pr in Hp.
      destruct (posted_posting s g _ j act Hp) as [H|[-> ->]]; [now left|].
      right. intros x0 y0 E k _ _. injection E as <- <-. now apply posted_unapart. }
  assert (D0 : names_apart s0) by (unfold names_apart; rewrite (proj1 A0); exact (proj1 F)).
  destruct (unmatched L x y && _).
  - destruct (met_conflict_alike s0 g (Conflict Unequal (kept_sources s [FromRun None])) (Some (OfValue x)) D0) as (Ar & Pr & Sr).
    exact (Done _ G Ar Pr (Sr S0)).
  - exact (Done _ G (tasks_alike _ _) (fun _ => eq_refl) S0).
Qed.

Lemma incl_cons_mid {X} (x : X) l1 l2 : incl (l1 ++ x :: l2) (x :: l1 ++ l2).
Proof.
  intros z Hz. apply in_app_or in Hz as [Hz|[<- | Hz]]; [right; apply in_or_app; now left|now left|right; apply in_or_app; now right].
Qed.

Lemma incl_app_mono {X} (l1 l1' l2 : list X) : incl l1 l1' -> incl (l1 ++ l2) (l1' ++ l2).
Proof. intros I z Hz. apply in_app_or in Hz as [Hz|Hz]; apply in_or_app; [left; now apply I|now right]. Qed.

(* ------------------------------------------------------------ the three, by their fuel *)

Definition equate_ok (n : nat) : Prop :=
  forall s g by0 kept br a b Qv Qp, fit s -> In g (map gid (groups s)) -> In a U -> In b U -> incl Qp Qv ->
    3 * classes_left s + 1 <= n -> met2 s ((g, a, b) :: Qv) ((g, a, b) :: Qp) ->
    after s (equate L n s g by0 kept br a b) Qv Qp.

Definition meet_ok (n : nat) : Prop :=
  forall s g by_ c1 c2 Qv Qp, fit s -> In g (map gid (groups s)) -> incl c1 U -> incl c2 U -> incl Qp Qv ->
    3 * classes_left s + 3 <= n -> met2 s (Qv ++ owed_meeting g c1 c2) Qp -> after s (meet L n s g by_ c1 c2) Qv Qp.

Definition meet_one_ok (n : nat) : Prop :=
  forall s g by_ x y Qv Qp, fit s -> In g (map gid (groups s)) -> In x U -> In y U -> incl Qp Qv ->
    3 * classes_left s + 2 <= n -> met2 s (Qv ++ owed_pair g x y) Qp -> after s (meet_one L n s g by_ x y) Qv Qp.

Hypothesis Uparts : forall u h ps, In u U -> shape_of L u = HeadOver h ps -> incl ps U.

(* The parts of a pair taken apart, told one by one. *)
Lemma parts_fold m (HE : equate_ok m) by_ g pairs : forall s Qv Qp, fit s -> In g (map gid (groups s)) ->
  (forall e, In e pairs -> In (fst e) U /\ In (snd e) U) -> incl Qp Qv -> 3 * classes_left s + 1 <= m ->
  met2 s (Qv ++ map (fun e => (g, fst e, snd e)) pairs) (Qp ++ map (fun e => (g, fst e, snd e)) pairs) ->
  after s (fold_left (fun s' e => equate L m s' g by_ None false (fst e) (snd e)) pairs s) Qv Qp.
Proof.
  induction pairs as [|e rest IH]; intros s Qv Qp F Hg Pu I Fu M; cbn [fold_left].
  - rewrite !app_nil_r in M. now apply after_refl.
  - set (f := fun e : value * value => (g, fst e, snd e)).
    assert (A1 : after s (equate L m s g by_ None false (fst e) (snd e)) (Qv ++ map f rest) (Qp ++ map f rest)).
    { apply HE; try assumption; [apply (Pu e); now left|apply (Pu e); now left|now apply incl_app_mono|].
      apply (met2_incl _ (Qv ++ map f (e :: rest)) (Qp ++ map f (e :: rest))); [apply incl_cons_mid|apply incl_cons_mid|exact M]. }
    apply (after_trans _ _ _ _ _ _ _ A1). destruct A1 as (G1 & F1 & C1 & M1).
    apply IH; [exact F1|rewrite (gids_grown _ _ _ (proj1 G1)); exact Hg|intros; apply Pu; now right|exact I|lia|exact M1].
Qed.

Lemma act_eqb_equated x y c d : act_eqb (Equated x y) (Equated c d) = true -> c = x /\ d = y.
Proof. cbn. intros E. apply andb_prop in E as [E1 E2]. apply value_eqb_true in E1, E2. now subst. Qed.

Lemma in_combine_same {X} (l : list X) p q : In (p, q) (combine l l) -> p = q.
Proof. intros H. destruct (in_combine_nth _ _ _ _ H) as (i & H1 & H2). congruence. Qed.

Lemma owed_pair_swap g x y j p q : In (j, p, q) (owed_pair g x y) -> In (j, q, p) (owed_pair g y x).
Proof.
  unfold owed_pair. destruct (taken_apart L x y) as [pairs|] eqn:T; [|intros []].
  apply taken_apart_some in T as (hx & hy & xs & ys & Sx & Sy & Hk & Hl & ->).
  rewrite (taken_apart_heads y x hy hx ys xs Sy Sx (eq_sym Hk) (eq_sym Hl)). intros H. apply in_map_iff in H as ([p0 q0] & E & H).
  cbn in E. injection E as <- <- <-. apply in_map_iff. exists (q0, p0). split; [reflexivity|].
  destruct (in_combine_nth _ _ _ _ H) as (i & H1 & H2). exact (nth_combine _ _ _ _ _ H2 H1).
Qed.

(* Views whose owed meetings each joins already. *)
Lemma met2_settle s Qv Qp P :
  (forall k, In k (map gid (groups s)) -> forall j p q, In (j, p, q) P -> In j (chain s k) -> joined s k Qv p q) ->
  met2 s (Qv ++ P) Qp -> met2 s Qv Qp.
Proof.
  intros H M k Hk. destruct (M k Hk) as [V Pm]. split; [|exact Pm].
  intros v w h ps F Mk Sv O C. apply (parts_joined_by s k (Qv ++ P)); [|exact (V v w h ps F Mk Sv O C)].
  intros x y. apply joined_by; [|apply rst_refl|apply rst_sym|apply rst_trans].
  intros a b [E|(j & Hj & Hq)]; [now apply joined_step|]. apply in_app_or in Hq as [Hq|Hq]; [now apply (joined_owed _ _ _ j)|].
  exact (H k Hk j a b Hq Hj).
Qed.

Lemma meet_one_step m : equate_ok m -> meet_one_ok (S m).
Proof.
  intros HE s g by_ x y Qv Qp F Hg Hx Hy I Fu M. cbn [meet_one].
  destruct (oriented L x y) as [x' y'] eqn:O.
  assert (Or : (x' = x /\ y' = y) \/ (x' = y /\ y' = x))
    by (destruct (oriented_cases x y) as [E|E]; rewrite O in E; injection E as <- <-; [now left|now right]).
  destruct (value_eqb x' y' || posted_here s g (Equated x' y')) eqn:E.
  - apply after_refl; [exact F|]. apply (met2_settle s Qv Qp (owed_pair g x y)); [|exact M].
    intros k Hk j p q Hq Hj. assert (Ej : j = g) by (unfold owed_pair in Hq; destruct (taken_apart L x y); [|destruct Hq];
                                                     apply in_map_iff in Hq as (? & Eq & _); now injection Eq).
    subst j. unfold owed_pair in Hq. destruct (taken_apart L x y) as [pairs|] eqn:T; [|destruct Hq].
    apply in_map_iff in Hq as ([p0 q0] & Eq & Hq). injection Eq as -> ->. cbn in Hq.
    apply taken_apart_some in T as (hx & hy & xs & ys & Sx & Sy & Hkey & Hl & ->).
    apply orb_true_iff in E as [E|E].
    + apply value_eqb_true in E. subst y'. assert (x = y) by (destruct Or as [[-> ->]|[-> ->]]; reflexivity). subst y.
      rewrite Sx in Sy. injection Sy as <- <-. rewrite (in_combine_same _ _ _ Hq). apply rst_refl.
    + unfold posted_here in E. apply existsb_exists in E as (act & Ha & E).
      destruct act as [?|c d]; [discriminate|]. apply act_eqb_equated in E as [-> ->].
      destruct (M k Hk) as [_ P]. set (j' := g). assert (Hj'k : In j' (chain s k)) by exact Hj.
      destruct (in_combine_nth _ _ _ _ Hq) as (i & Hp & Hq').
      apply (joined_incl _ _ Qp); [exact I|].
      destruct Or as [[-> ->]|[-> ->]].
      * exact (P j' x y Hj'k Ha hx hy xs ys Sx Sy Hkey Hl i p q Hp Hq').
      * apply joined_sym. exact (P j' y x Hj'k Ha hy hx ys xs Sy Sx (eq_sym Hkey) (eq_sym Hl) i q p Hq' Hp).
  - destruct (taken_apart L x' y') as [pairs|] eqn:T.
    + set (pp := map (fun e => (g, fst e, snd e)) pairs).
      set (s0 := posting s g (Equated x' y')).
      assert (A0 : alike_layers s s0) by exact (posting_alike s g _ (proj1 F)).
      assert (Own : owed_pair g x' y' = pp) by (unfold owed_pair; now rewrite T).
      assert (M0 : met2 s (Qv ++ pp) (Qp ++ pp)).
      { apply (met2_by s (Qv ++ owed_pair g x y) Qp); [|intros; now apply (joined_incl _ _ Qp); [apply incl_appl, incl_refl|]|exact M].
        intros k a b. apply joined_swap. intros j a' b' H. apply in_app_or in H as [H|H]; [left; apply in_or_app; now left|].
        rewrite <- Own. destruct Or as [[-> ->]|[-> ->]]; [left; apply in_or_app; now right|right; apply in_or_app; right; now apply owed_pair_swap]. }
      assert (A1 : after s s0 (Qv ++ pp) (Qp ++ pp)).
      { split; [exact (posting_grown _ s g _ (proj1 F))|split; [|split]].
        - apply (fit_alike s s0 A0); [apply store_in_posting, (proj2 (proj2 F))|exact F].
        - rewrite (classes_left_alike _ _ A0). lia.
        - apply (met2_alike s s0 _ _ A0); [|exact M0]. intros j act Hp. destruct (posted_posting s g _ j act Hp) as [H|[-> ->]]; [now left|].
          right. intros x0 y0 Ea k _ Hgk. injection Ea as <- <-. apply (posted_pair_joined _ _ _ _ _ g Hgk).
          rewrite Own. apply incl_appr, incl_refl. }
      apply (after_trans _ _ _ _ _ _ _ A1).
      match goal with |- after _ (if _ then _ else ?r) _ _ =>
        assert (Hr : after s0 r Qv Qp); [|destruct (heads_apart L x' y'); [now apply after_with_task|exact Hr]] end.
      destruct A1 as (G1 & F1 & C1 & M1).
      apply parts_fold; [exact HE|exact F1|rewrite (gids_grown _ _ _ (proj1 G1)); exact Hg| |exact I|lia|exact M1].
      apply taken_apart_some in T as (hx & hy & xs & ys & Sx & Sy & _ & Hl & ->).
      assert (Ux : In x' U) by (destruct Or as [[-> ->]|[-> ->]]; assumption).
      assert (Uy : In y' U) by (destruct Or as [[-> ->]|[-> ->]]; assumption).
      intros [p q] He. cbn. split; [exact (Uparts x' hx xs Ux Sx p (in_combine_l _ _ _ _ He))|exact (Uparts y' hy ys Uy Sy q (in_combine_r _ _ _ _ He))].
    + apply equation_task_after; [exact F|exact T|].
      assert (Txy : taken_apart L x y = None) by (destruct Or as [[-> ->]|[-> ->]]; [exact T|exact (taken_apart_swap _ _ T)]).
      assert (Ep : owed_pair g x y = []) by (unfold owed_pair; now rewrite Txy).
      rewrite Ep, app_nil_r in M. exact M.
Qed.

Lemma meet_step m : meet_one_ok m -> meet_ok (S m).
Proof.
  intros HO s g by_ c1 c2 Qv Qp F Hg H1 H2 I Fu M. cbn [meet].
  assert (A1 : after s (match canonical L (values_in L c1), canonical L (values_in L c2) with
                        | Some x, Some y => meet_one L m s g by_ x y | _, _ => s end) Qv Qp).
  { rewrite owed_meeting_pair in M.
    destruct (canonical L (values_in L c1)) as [x|] eqn:Cx, (canonical L (values_in L c2)) as [y|] eqn:Cy;
      try (apply after_refl; [exact F|rewrite app_nil_r in M; exact M]).
    apply HO; try assumption; [| |lia].
    - apply H1. apply canonical_in in Cx. now apply values_in_iff in Cx.
    - apply H2. apply canonical_in in Cy. now apply values_in_iff in Cy. }
  revert A1. generalize (match canonical L (values_in L c1), canonical L (values_in L c2) with
                         | Some x, Some y => meet_one L m s g by_ x y | _, _ => s end). intros s1 A1.
  apply (after_trans _ _ _ _ _ _ _ A1). destruct A1 as (G1 & F1 & C1 & M1).
  repeat match goal with |- context [match ?z with _ => _ end] => destruct z eqn:? end;
    try (apply after_refl; assumption).
  apply equation_task_after; [exact F1| |exact M1].
  match goal with H : least_by _ (filter _ (c1 ++ c2)) = Some ?x |- taken_apart L ?x _ = None =>
    apply least_by_in, filter_In in H as [_ Sx]; unfold taken_apart; destruct (shape_of L x); try discriminate; reflexivity end.
Qed.

(* The condition on which `equate` meets the two classes in a group inside. *)
Definition inner_cond (s s1 : state) g (a b : value) (h : group) : bool :=
  strictly s1 (gid h) g && negb (same_class s (gid h) a b) && negb (absorbed_by s a b (gid h))
  && (holds_more L s (gid h) (class_of s g a) a || holds_more L s (gid h) (class_of s g b) b).

Lemma owed_inside_cond s s1 g a b h : owed_inside s s1 g a b h =
  if inner_cond s s1 g a b h then owed_meeting (gid h) (class_of s (gid h) a) (class_of s (gid h) b) else [].
Proof. reflexivity. Qed.

(* The meetings in the groups inside, one by one. *)
Lemma inner_fold m (HM : meet_ok m) s s1 g a b (Fn : state -> group -> state) Qv Qp l :
  incl Qp Qv -> store_in s -> In a U -> In b U ->
  (forall s' h, In h l -> inner_cond s s1 g a b h = false -> Fn s' h = s') ->
  (forall s' h, In h l -> inner_cond s s1 g a b h = true ->
     exists by_, Fn s' h = meet L m s' (gid h) by_ (class_of s (gid h) a) (class_of s (gid h) b)) ->
  (forall h, In h l -> In (gid h) (map gid (groups s1))) ->
  (forall h, In h l -> inner_cond s s1 g a b h = true -> 3 * classes_left s1 + 3 <= m) ->
  forall s', fit s' -> map gid (groups s') = map gid (groups s1) -> classes_left s' <= classes_left s1 ->
  met2 s' (Qv ++ flat_map (owed_inside s s1 g a b) l) Qp -> after s' (fold_left Fn l s') Qv Qp.
Proof.
  intros I S Ha Hb Hf Ht Hl Hu. induction l as [|h l IH]; intros s' F Gs Cs M; cbn [fold_left].
  - cbn in M. rewrite app_nil_r in M. now apply after_refl.
  - cbn [flat_map] in M.
    assert (A1 : after s' (Fn s' h) (Qv ++ flat_map (owed_inside s s1 g a b) l) Qp).
    { rewrite owed_inside_cond in M. destruct (inner_cond s s1 g a b h) eqn:C.
      - destruct (Ht s' h (or_introl eq_refl) C) as (by_ & ->).
        apply HM; [exact F|rewrite Gs; apply Hl; now left| | |intros z Hz; apply in_or_app; left; now apply I| |].
        + intros u Hu'. exact (class_in_U s _ a u S Ha Hu').
        + intros u Hu'. exact (class_in_U s _ b u S Hb Hu').
        + pose proof (Hu h (or_introl eq_refl) C). lia.
        + refine (met2_incl _ _ _ _ _ _ (incl_refl _) M). intros z Hz.
          rewrite !in_app_iff in *. tauto.
      - rewrite (Hf s' h (or_introl eq_refl) C). apply after_refl; [exact F|exact M]. }
    apply (after_trans _ _ _ _ _ _ _ A1). destruct A1 as (G1 & F1 & C1 & M1).
    apply IH; [intros; apply Hf; [now right|assumption]|intros; apply Ht; [now right|assumption]|intros; apply Hl; now right
              |intros h0 Hh0 C0; exact (Hu h0 (or_intror Hh0) C0)|exact F1|rewrite (gids_grown _ _ _ (proj1 G1)); exact Gs|lia|exact M1].
Qed.

Lemma no_inner s s1 g a b h : nested s -> (forall k, chain s1 k = chain s k) -> same_class s g a b = true ->
  inner_cond s s1 g a b h = false.
Proof.
  intros N C Sab. unfold inner_cond, strictly, within.
  destruct (existsb (same_path g) (chain s1 (gid h))) eqn:W; [|reflexivity].
  apply existsb_exists in W as (x & Hx & Ex). apply same_path_eq in Ex; subst x. rewrite C in Hx.
  rewrite (same_class_nested s (gid h) g a b N Hx Sab). cbn. destruct (negb (same_path (gid h) g)); reflexivity.
Qed.

Lemma flat_map_nil {X Y} (f : X -> list Y) l : (forall x, In x l -> f x = []) -> flat_map f l = [].
Proof. induction l as [|x l IH]; intros H; cbn; [reflexivity|]. rewrite (H x (or_introl eq_refl)), IH; [reflexivity|]. intros; apply H; now right. Qed.

Lemma added_after s g a b f br Q' Qp : fit s -> In a U -> In b U -> met2 (add_equation s g (Equality a b f br)) Q' Qp ->
  after s (add_equation s g (Equality a b f br)) Q' Qp.
Proof.
  intros (D & N & S) Ha Hb M. pose proof (add_grown s g (Equality a b f br) D) as G.
  split; [exact G|split; [|split; [exact (classes_left_grown _ _ _ (proj1 G))|exact M]]].
  split; [exact (names_apart_grown _ _ _ (proj1 G) D)|split; [exact (nested_grown _ _ _ (proj1 G) N)|now apply store_in_add]].
Qed.

(* A tell of two values one class holds already, by rule: added, and no
   meeting. *)
Lemma added_idle s g a b f br Qv Qp : fit s -> In g (map gid (groups s)) -> In a U -> In b U -> same_class s g a b = true ->
  met2 s ((g, a, b) :: Qv) ((g, a, b) :: Qp) -> after s (add_equation s g (Equality a b f br)) Qv Qp.
Proof.
  intros F Hg Ha Hb Sab M. apply added_after; [exact F|exact Ha|exact Hb|].
  pose proof (tell_owes s g a b f br Qv Qp (proj1 F) (proj1 (proj2 F)) Hg M) as T.
  assert (E1 : owed_at_tell s g a b = []) by (unfold owed_at_tell; now rewrite Sab).
  assert (E2 : flat_map (owed_inside s (add_equation s g (Equality a b f br)) g a b) (groups (add_equation s g (Equality a b f br))) = []).
  { apply flat_map_nil. intros h _. rewrite owed_inside_cond, no_inner; [reflexivity|exact (proj1 (proj2 F))| |exact Sab].
    exact (chain_grown _ _ _ (proj1 (add_grown s g _ (proj1 F)))). }
  rewrite E1, E2, !app_nil_r in T. exact T.
Qed.

Lemma joins_after_add s g a b f br : In g (map gid (groups s)) -> same_class (add_equation s g (Equality a b f br)) g a b = true.
Proof.
  intros Hg. apply (added_joins s g (Equality a b f br)). apply in_map_iff in Hg as (h & E & Hh).
  intros F. unfold find_group in F. apply (find_none _ _ F) in Hh. rewrite E, same_path_refl in Hh. discriminate.
Qed.

Lemma own_joins_after_add s g a b f br : In g (map gid (groups s)) -> own_class (add_equation s g (Equality a b f br)) g a b = true.
Proof.
  intros Hg. apply own_class_iff. apply in_map_iff in Hg as (h & E & Hh).
  destruct (find_group s g) as [hh|] eqn:Fg.
  - unfold layer_equations. rewrite find_add, Fg, same_path_refl. cbn.
    exact (fixpoint.lemmas.Covering.in_class_in (Equality a b f br :: equations hh) (Equality a b f br) (or_introl eq_refl)).
  - exfalso. unfold find_group in Fg. apply (find_none _ _ Fg) in Hh. rewrite E, same_path_refl in Hh. discriminate.
Qed.

Lemma own_not_view s g a b : same_class s g a b = false -> own_class s g a b = false.
Proof.
  intros N. destruct (own_class s g a b) eqn:E; [|reflexivity]. apply own_class_iff, own_in_view in E.
  apply in_class_same in E. congruence.
Qed.

Lemma equate_step m : meet_ok m -> equate_ok (S m).
Proof.
  intros HM s g by0 kept br a b Qv Qp F Hg Ha Hb I Fu M. cbn [equate].
  destruct (same_class s g a b && negb br) eqn:E1.
  - apply andb_prop in E1 as [Sab _].
    destruct (existsb (value_eqb b) (class_in (layer_equations s g) a)) eqn:Own.
    + destruct (mode_of s).
      * apply after_refl; [exact F|]. apply (met2_discharge s [(g, a, b)]); [exact (proj1 (proj2 F))| |exact M].
        intros j a' b' [E|[]]. injection E as <- <- <-. exact Sab.
      * now apply added_idle.
    + (* the view holds the two one and the group's own layer does not:
         added there, and the layer's two classes meet *)
      assert (A1 : after s (add_equation s g (Equality a b (told_from (meeting L s g by0 a b)) false)) Qv Qp)
        by (now apply added_idle).
      set (s1 := add_equation s g (Equality a b (told_from (meeting L s g by0 a b)) false)) in *.
      assert (Drop : classes_left s1 < classes_left s)
        by (apply (classes_left_drop _ s s1 g a b (proj1 (proj1 A1)) Hg Ha Hb Own); apply own_joins_after_add, Hg).
      change (marked_as s g is_unequal (OfValue a) || marked_as s g is_unequal (OfValue b)) with (absorbed_by s a b g).
      destruct (absorbed_by s a b g); [exact A1|].
      apply (after_trans _ _ _ _ _ _ _ A1). destruct A1 as (G1 & F1 & C1 & M1).
      apply HM; try assumption.
      * rewrite (gids_grown _ _ _ (proj1 G1)); exact Hg.
      * intros u Hu. exact (class_in_U s _ a u (proj2 (proj2 F)) Ha (own_in_view _ _ _ _ Hu)).
      * intros u Hu. exact (class_in_U s _ b u (proj2 (proj2 F)) Hb (own_in_view _ _ _ _ Hu)).
      * lia.
      * exact (met2_incl _ _ _ _ _ (incl_appl _ (incl_refl _)) (incl_refl _) M1).
  - pose proof (tell_owes s g a b (told_from (meeting L s g by0 a b)) br Qv Qp (proj1 F) (proj1 (proj2 F)) Hg M) as T.
    set (s1 := add_equation s g (Equality a b (told_from (meeting L s g by0 a b)) br)) in *.
    assert (Ch : forall k, chain s1 k = chain s k) by exact (chain_grown _ _ _ (proj1 (add_grown s g _ (proj1 F)))).
    assert (A1 : after s s1 (Qv ++ owed_at_tell s g a b ++ flat_map (owed_inside s s1 g a b) (groups s1)) Qp)
      by (apply added_after; assumption).
    assert (Gs1 : map gid (groups s1) = map gid (groups s)) by exact (after_gids _ _ _ _ A1).
    apply (after_trans _ _ _ _ _ _ _ A1). destruct A1 as (G1 & F1 & C1 & M1).
    set (Mf := flat_map (owed_inside s s1 g a b) (groups s1)) in *.
    assert (Inner : forall s2, after s1 s2 (Qv ++ Mf) Qp ->
              (forall h, In h (groups s1) -> inner_cond s s1 g a b h = true -> 3 * classes_left s1 + 3 <= m) ->
              after s1 (fold_left (fun s' h =>
                   if strictly s1 (gid h) g && negb (same_class s (gid h) a b) && negb (absorbed_by s a b (gid h))
                      && (holds_more L s (gid h) (class_of s g a) a || holds_more L s (gid h) (class_of s g b) b) then
                     meet L m s' (gid h)
                       (match match kept with
                              | Some c => find (fun x => is_opened x && made_inside L s1 c (OnHole x) && made_inside L s1 (gid h) (OnHole x)
                                                         && negb (within s1 (gid h) c)) (holes_of L [a; b])
                              | None => None end with
                        | Some x => Teller (told_from (meeting L s g by0 a b)) (Some x)
                        | None => meeting L s g by0 a b end)
                       (class_of s (gid h) a) (class_of s (gid h) b)
                   else s') (outside_in s1 (groups s1)) s2) Qv Qp).
    { intros s2 A2 Fh. apply (after_trans _ _ _ _ _ _ _ A2). destruct A2 as (G2 & F2 & C2 & M2).
      assert (M2' : met2 s2 (Qv ++ flat_map (owed_inside s s1 g a b) (outside_in s1 (groups s1))) Qp).
      { refine (met2_incl _ _ _ _ _ _ (incl_refl _) M2). apply incl_app; [apply incl_appl, incl_refl|apply incl_appr].
        intros z Hz. apply in_flat_map in Hz as (h & Hh & Hz). apply in_flat_map. exists h.
        split; [now apply outside_in_iff|exact Hz]. }
      assert (Fh' : forall h, In h (outside_in s1 (groups s1)) -> inner_cond s s1 g a b h = true -> 3 * classes_left s1 + 3 <= m)
        by (intros h Hh; apply Fh; now apply outside_in_iff in Hh).
      apply (inner_fold m HM s s1 g a b); try assumption.
      - exact (proj2 (proj2 F)).
      - intros s' h _ C. unfold inner_cond in C. now rewrite C.
      - intros s' h _ C. unfold inner_cond in C. rewrite C. eexists; reflexivity.
      - intros h Hh. apply in_map. now apply outside_in_iff in Hh.
      - exact (gids_grown _ _ _ (proj1 G2)). }
    destruct (same_class s g a b) eqn:Sab.
    + apply Inner; [|intros h _ C; rewrite no_inner in C; [discriminate|exact (proj1 (proj2 F))|exact Ch|exact Sab]].
      apply after_refl; [exact F1|]. refine (met2_incl _ _ _ _ _ _ (incl_refl _) M1). intros z Hz.
      unfold owed_at_tell in Hz. rewrite Sab in Hz. exact Hz.
    + assert (Drop : classes_left s1 < classes_left s)
        by (apply (classes_left_drop _ s s1 g a b (proj1 G1) Hg Ha Hb (own_not_view _ _ _ _ Sab)); apply own_joins_after_add, Hg).
      apply Inner; [|intros; lia]. cbn [orb].
      change (marked_as s g is_unequal (OfValue a) || marked_as s g is_unequal (OfValue b)) with (absorbed_by s a b g).
      destruct (absorbed_by s a b g) eqn:Ab.
      * apply after_refl; [exact F1|]. unfold owed_at_tell in M1. rewrite Sab, Ab in M1. exact M1.
      * apply HM; try assumption.
        -- rewrite Gs1; exact Hg.
        -- intros u Hu. exact (class_in_U s _ a u (proj2 (proj2 F)) Ha Hu).
        -- intros u Hu. exact (class_in_U s _ b u (proj2 (proj2 F)) Hb Hu).
        -- intros z Hz. apply in_or_app. left. now apply I.
        -- lia.
        -- unfold owed_at_tell in M1. rewrite Sab, Ab in M1. cbn [orb] in M1.
           refine (met2_incl _ _ _ _ _ _ (incl_refl _) M1). intros z Hz.
           rewrite !in_app_iff in *. tauto.
Qed.

Lemma meets_all n : equate_ok n /\ meet_ok n /\ meet_one_ok n.
Proof.
  induction n as [|m (HE & HM & HO)].
  - unfold equate_ok, meet_ok, meet_one_ok. split; [|split]; intros; lia.
  - split; [exact (equate_step m HM)|split; [exact (meet_step m HO)|exact (meet_one_step m HE)]].
Qed.
End Reach.

(* ------------------------------------------------------------ the tell *)

Section Told.
(* The language's measure: a value's parts lie below it (`value_laws`). *)
Hypothesis Hd : forall v h ps, shape_of L v = HeadOver h ps -> forall p, In p ps -> depth L p < depth L v.

Lemma below_has n v : In v (below_values L n v).
Proof. destruct n; cbn; now left. Qed.

Lemma below_parts n v : depth L v < n -> forall u h ps, In u (below_values L n v) -> shape_of L u = HeadOver h ps ->
  incl ps (below_values L n v).
Proof.
  revert v; induction n as [|n IH]; intros v Dv u h ps Hu Su p Hp; [lia|].
  cbn in Hu |- *. destruct Hu as [<- | Hu].
  - right. rewrite Su. apply in_flat_map. exists p. split; [exact Hp|apply below_has].
  - right. destruct (shape_of L v) as [|h' vs| |] eqn:Sv; try destruct Hu. apply in_flat_map in Hu as (p' & Hp' & Hu).
    apply in_flat_map. exists p'. split; [exact Hp'|].
    assert (Dp : depth L p' < n) by (pose proof (Hd v h' vs Sv p' Hp'); lia).
    exact (IH p' Dp u h ps Hu Su p Hp).
Qed.

Lemma universe_parts s vs u h ps : In u (universe L s vs) -> shape_of L u = HeadOver h ps -> incl ps (universe L s vs).
Proof.
  intros Hu Su p Hp. unfold universe in *. apply in_flat_map in Hu as (x & Hx & Hu). apply in_flat_map.
  exists x. split; [exact Hx|]. unfold subterms in *. exact (below_parts _ x (Nat.lt_succ_diag_r _) u h ps Hu Su p Hp).
Qed.

Lemma universe_has s vs v : In v vs -> In v (universe L s vs).
Proof. intros H. unfold universe. apply in_flat_map. exists v. split; [apply in_or_app; now left|apply below_has]. Qed.

Lemma store_in_universe s vs : store_in (universe L s vs) s.
Proof.
  intros hh e Hh He. assert (St : forall v, In v [one e; other e] -> In v (universe L s vs)).
  { intros v Hv. unfold universe. apply in_flat_map. exists v. split; [|apply below_has]. apply in_or_app; right.
    unfold store_values. apply in_flat_map. exists hh. split; [exact Hh|]. apply in_flat_map. now exists e. }
  split; apply St; [now left|right; now left].
Qed.

Lemma sum_bound (f : list nat -> nat) c l : (forall k, f k <= c) -> list_sum (map f l) <= length l * c.
Proof. intros H. induction l as [|k l IH]; cbn [map length]; [cbn; lia|]. rewrite lsum_cons, Nat.mul_succ_l. pose proof (H k). lia. Qed.

Lemma classes_left_bound U s : classes_left U s <= length (groups s) * length U.
Proof. unfold classes_left. rewrite <- (length_map gid (groups s)). apply sum_bound. intros k. apply apart_count_le. Qed.

Theorem equated_meets s g by0 kept br a b Qv Qp : names_apart s -> nested s -> In g (map gid (groups s)) -> incl Qp Qv ->
  met2 s ((g, a, b) :: Qv) ((g, a, b) :: Qp) -> met2 (equated L s g by0 kept br a b) Qv Qp /\
  names_apart (equated L s g by0 kept br a b) /\ nested (equated L s g by0 kept br a b) /\
  grown (fun _ => True) s (equated L s g by0 kept br a b).
Proof.
  intros D N Hg I M. set (U := universe L s [a; b]).
  destruct (meets_all U (universe_parts s [a; b]) (meeting_depth L s a b)) as [HE _].
  unfold equated. destruct (HE s g by0 kept br a b Qv Qp) as (G & (D' & N' & _) & _ & R).
  - split; [exact D|split; [exact N|apply store_in_universe]].
  - exact Hg.
  - apply universe_has. now left.
  - apply universe_has. right. now left.
  - exact I.
  - unfold meeting_depth. fold U. pose proof (classes_left_bound U s) as B.
    assert (B2 : length (groups s) * length U <= S (length U) * S (length (groups s)))
      by (rewrite (Nat.mul_comm (length (groups s))); apply Nat.mul_le_mono; lia).
    rewrite <- Nat.mul_assoc. set (P := S (length U) * S (length (groups s))) in *.
    set (P' := length (groups s) * length U) in *. lia.
  - exact M.
  - split; [exact R|split; [exact D'|split; [exact N'|exact G]]].
Qed.
End Told.

(* ------------------------------------------------------------ the statement *)

Lemma root_chain s r : find_group s [] = Some r -> up r = [] -> chain s [] = [[]].
Proof.
  intros Fr Ur. assert (U' : up_of s [] = []) by (unfold up_of; now rewrite Fr).
  unfold chain. destruct (length (groups s)) as [|n]; [reflexivity|]. cbn [climb]. rewrite U'. reflexivity.
Qed.

(* A view no group names reads Root's layer alone. *)
Lemma outside_reads_root s g r : find_group s [] = Some r -> up r = [] -> find_group s g = None ->
  chain s g = [g; []] \/ g = [].
Proof.
  intros Fr Ur Fg. destruct g as [|x g]; [now right|left].
  assert (Up : up_of s (x :: g) = []) by (unfold up_of; now rewrite Fg).
  assert (Hn : length (groups s) <> 0).
  { intros E. apply length_zero_iff_nil in E. unfold find_group in Fr. rewrite E in Fr. discriminate. }
  unfold chain. destruct (length (groups s)) as [|n] eqn:En; [contradiction|].
  cbn [climb]. rewrite Up. cbn -[climb up_of]. f_equal.
  destruct n; [reflexivity|]. cbn [climb]. unfold up_of at 1. rewrite Fr, Ur. reflexivity.
Qed.

Lemma joined_nil_same s k x y : joined s k [] x y -> same_class s k x y = true.
Proof.
  apply (joined_by (fun x y => same_class s k x y = true)).
  - intros a b [H|(j & _ & [])]. exact H.
  - apply same_class_same.
  - apply same_class_sym.
  - apply same_class_trans.
Qed.

(* `one_head_parts_one` holds where every state a run reaches is
   met with nothing owed, and holds Root as its own parent. *)
Definition reached_met : Prop :=
  forall s, laws L -> reached L s -> met s [] /\ exists r, find_group s [] = Some r /\ up r = [].

Theorem one_head_parts_one_holds : reached_met -> one_head_parts_one L.
Proof.
  intros R s g v w h h' ps qs i p q Hl Hr _ F Mk O C Sv Sw Hp Hq.
  destruct (R s Hl Hr) as [M Root].
  destruct (O w h' qs (proj1 (in_class_same _ _ _ _) C) Sw) as [Kq Lq].
  assert (View : forall k, In k (map gid (groups s)) -> failed_at s k = false -> marked s k (OfValue v) = false ->
                   one_shape s k v (head_key L h) (length ps) -> same_class s k v w = true -> same_class s k p q = true).
  { intros k Hk Fk Mk' Ok Ck. destruct (M k Hk) as [V _]. apply joined_nil_same.
    exact (V v w h ps Fk Mk' Sv Ok Ck h h' ps qs Sv Sw (eq_sym Kq) (eq_sym Lq) i p q Hp Hq). }
  destruct (find_group s g) as [hg|] eqn:Fg.
  - apply find_group_some in Fg as [Hh <-]. apply View; [now apply in_map|assumption..].
  - destruct Root as (r & Fr & Ur). destruct (outside_reads_root s g r Fr Ur Fg) as [Cg| ->]; [|congruence].
    (* [g]'s view is Root's *)
    pose proof (root_chain s r Fr Ur) as Ch.
    assert (Hroot : In [] (map gid (groups s))) by (apply find_group_some in Fr as [Hr' Er]; rewrite <- Er; now apply in_map).
    assert (St : store_at s g = store_at s []).
    { unfold store_at. rewrite Cg, Ch. cbn. unfold layer_equations at 1. now rewrite Fg. }
    assert (Cl : forall x, class_of s g x = class_of s [] x) by (intros x; unfold class_of; now rewrite St).
    assert (Sc : forall x y, same_class s g x y = same_class s [] x y) by (intros x y; unfold same_class; now rewrite Cl).
    assert (Fl : failed_at s g = failed_at s []) by (unfold failed_at; rewrite Cg, Ch; cbn; now rewrite Fg).
    assert (En : entries_around s g = entries_around s []) by (unfold entries_around; rewrite Cg, Ch; cbn; now rewrite Fg).
    rewrite Sc. apply View; [exact Hroot|now rewrite <- Fl| | |now rewrite <- Sc].
    + assert (Mr : marked s g (OfValue v) = marked s [] (OfValue v)).
      { unfold marked, marked_as. rewrite En. apply existsb_ext. intros e. f_equal. destruct (snd e) as [y|]; [|reflexivity].
        destruct y; unfold same_subject; [now rewrite Sc|reflexivity]. }
      now rewrite <- Mr.
    + intros u h'' us Hu Su. apply (O u h'' us); [now rewrite Cl|exact Su].
Qed.
End Classes.
