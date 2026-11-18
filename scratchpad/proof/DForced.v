(* What every design keeps, over Design.v: the readings separate, so any
   system that behaves as the design keeps at least what the design's
   readings see.

   - `readings_separate_store`: two stores that every program, under every rule
     and declaration, treats alike in both directions give every fact the
     same answer and have the same place (what a cell is named by: the
     innermost and outermost questions open, the step, and the place
     inside the block), scope and contexts in force. A fact's answer is told apart by `AtLeast`, which
     needs of each fact's join that it holds what it holds
     (`improve f a a = Some a`) and that two answers each at least the
     other are one. The checks kept are not read by a reading; what any
     system must keep of them is `Waiting.v`'s. *)
From Stdlib Require Import List Arith Lia.
From Stdlib Require Cantor.
From Proof Require Import Design DCore DKey.
Import ListNotations.

Section Separate.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Hypothesis holds_itself : forall f a, improve f a a = Some a.
Hypothesis antisymmetric : forall f a b, improve f a b = Some b -> improve f b a = Some a -> a = b.

Definition indistinct (s t : state) :=
  forall rule declare p o s1, run improve final cells_of rule declare s p o s1 -> exists t1, run improve final cells_of rule declare t p o t1.

Definition inforce (s : state) c := match find (forces s) c with Some o => o | None => None end.

(* What a reading sees of where a run is: the innermost question open and
   the step in its rule (through a name), the outermost question open and
   the place inside the block (through a hole). The steps outside the
   block, where the conductor asked it, are seen by no reading. *)
Definition seen_place (s : state) :=
  (hd_error (maker s), here (place s), outermost (maker s), block_place (place s)).

Definition alike_seen (s t : state) :=
  (forall f, find (facts s) f = find (facts t) f) /\ seen_place s = seen_place t /\ scope s = scope t /\
  (forall c, inforce s c = inforce t c) /\ (forall q, find (open s) q = find (open t) q).

Definition plain (q : question) := match q with Ruled _ _ => False | _ => True end.

Lemma ask_ret rule declare s q o s1 :
  reading improve final s q = Some (o, s1) -> run improve final cells_of rule declare s (Ask q Ret) o s1.
Proof.
  intros e. assert (N : asked_now declare q = true) by (destruct q; simpl in *; congruence).
  destruct o as [r|x].
  - eapply run_ask; [auto | apply asked_here; eauto | constructor].
  - apply run_ask_stops; [auto |]. apply asked_here. auto.
Qed.

Lemma ask_ret_inv rule declare s q o s1 :
  plain q -> run improve final cells_of rule declare s (Ask q Ret) o s1 -> exists s2, reading improve final s q = Some (o, s2).
Proof.
  intros P H. assert (N : asked_now declare q = true) by (destruct q; simpl in *; auto; contradiction).
  inversion H; subst; try congruence;
    match goal with A : asked _ _ _ _ _ _ _ _ _ |- _ => inversion A; subst end;
    try (simpl in P; contradiction);
    try (match goal with K : run _ _ _ _ _ _ (Ret _) _ _ |- _ => inversion K; subst end); eauto.
Qed.

(* What a plain question gives on one store, it gives on the other. *)
Lemma same_reading s t q o s1 :
  indistinct s t -> plain q -> reading improve final s q = Some (o, s1) ->
  exists t1, reading improve final t q = Some (o, t1).
Proof.
  intros I P e. destruct (I (fun _ => Ret (Ok 0)) (fun _ => Declared One (fun _ _ => None) (fun _ => true) None 0)
                            (Ask q Ret) o s1 (ask_ret _ _ _ _ _ _ e)) as [t1 H].
  eapply ask_ret_inv; eauto.
Qed.

Lemma at_least_refl f w : at_least improve f w w = true.
Proof. unfold at_least. rewrite holds_itself, Nat.eqb_refl. auto. Qed.

Lemma facts_alike s t f :
  indistinct s t -> indistinct t s -> find (facts s) f = find (facts t) f.
Proof.
  intros I J.
  assert (D : forall a b w, indistinct a b -> find (facts a) f = Some w ->
              exists w', find (facts b) f = Some w' /\ at_least improve f w w' = true).
  { intros a b w I' e.
    destruct (same_reading a b (AtLeast (fact_of_code f) w) (Gives (Ok 0)) a I') as [b1 E].
    - simpl. auto.
    - simpl. rewrite fact_of_code_code, e, at_least_refl. auto.
    - simpl in E. rewrite fact_of_code_code in E. destruct (find (facts b) f) as [w'|]; [| discriminate].
      destruct (at_least improve f w w') eqn:x; [| discriminate]. eauto. }
  destruct (find (facts s) f) as [w|] eqn:es, (find (facts t) f) as [w'|] eqn:et.
  - destruct (D s t w I es) as [u [eu L]]. rewrite et in eu. inversion eu; subst.
    destruct (D t s u J et) as [u' [eu' L']]. rewrite es in eu'. inversion eu'; subst.
    unfold at_least in L, L'.
    match type of L with context [improve f ?a ?b] => destruct (improve f a b) as [x|] eqn:j1; [| discriminate] end.
    match type of L' with context [improve f ?a ?b] => destruct (improve f a b) as [y|] eqn:j2; [| discriminate] end.
    apply Nat.eqb_eq in L. apply Nat.eqb_eq in L'. subst. f_equal. eapply antisymmetric; eauto.
  - destruct (D s t w I es) as [u [eu _]]. congruence.
  - destruct (D t s w' J et) as [u [eu _]]. congruence.
  - auto.
Qed.

Lemma reading_value s t q v w s1 t1 :
  reading improve final s q = Some (Gives v, s1) -> reading improve final t q = Some (Gives w, t1) ->
  indistinct s t -> plain q -> v = w.
Proof.
  intros e1 e2 I P. destruct (same_reading s t q (Gives v) s1 I P e1) as [t2 E]. congruence.
Qed.

Lemma entry_of s l see : entry s l see = match option_map see (nth_error (scope s) l) with Some x => Ok x | None => Refused no_entry end.
Proof. unfold entry. destruct (nth_error (scope s) l); auto. Qed.

Lemma bindings_equal (l m : list binding) :
  length l = length m ->
  (forall i, option_map type_ (nth_error l i) = option_map type_ (nth_error m i)) ->
  (forall i, option_map (fun b => code (value b)) (nth_error l i) = option_map (fun b => code (value b)) (nth_error m i)) ->
  (forall i, option_map (fun b => code (known b)) (nth_error l i) = option_map (fun b => code (known b)) (nth_error m i)) ->
  l = m.
Proof.
  revert m. induction l as [|[t v k] l IH]; intros [|[t' v' k'] m]; simpl; intros L T V K; try discriminate; auto.
  specialize (T 0) as T0. specialize (V 0) as V0. specialize (K 0) as K0. simpl in *.
  inversion T0. inversion V0 as [V1]. inversion K0 as [K1].
  apply code_injective in V1. apply code_injective in K1. subst. f_equal.
  apply IH; auto; intros i; [apply (T (S i)) | apply (V (S i)) | apply (K (S i))].
Qed.

Lemma result_of_option (a b : option nat) :
  match a with Some x => Ok x | None => Refused no_entry end = match b with Some x => Ok x | None => Refused no_entry end -> a = b.
Proof. destruct a, b; simpl; congruence. Qed.

Theorem readings_separate_store s t :
  indistinct s t -> indistinct t s ->
  (forall f, find (facts s) f = find (facts t) f) /\ seen_place s = seen_place t /\ scope s = scope t /\
  (forall c, inforce s c = inforce t c).
Proof.
  intros I J. split; [intros f; apply facts_alike; auto |].
  assert (R : forall q v w s1 t1, plain q -> reading improve final s q = Some (Gives v, s1) ->
              reading improve final t q = Some (Gives w, t1) -> v = w) by (intros; eapply reading_value; eauto).
  split; [| split].
  - pose proof (R (NewCell Name)) as RN. simpl in RN. specialize (RN _ _ _ _ Logic.I eq_refl eq_refl).
    pose proof (R (NewCell Hole)) as RH. simpl in RH. specialize (RH _ _ _ _ Logic.I eq_refl eq_refl).
    injection RN as RN. injection RH as RH. unfold cell_name in RN, RH.
    apply to_nat_injective in RN. destruct RN as [_ RN]. apply to_nat_injective in RN. destruct RN as [K H].
    apply code_injective in K.
    apply to_nat_injective in RH. destruct RH as [RH RB]. injection RH as RH. apply code_injective in RH.
    apply path_code_injective in RB. unfold seen_place. rewrite K, H, RH, RB. reflexivity.
  - apply bindings_equal.
    + specialize (R Depth). simpl in R. specialize (R _ _ _ _ Logic.I eq_refl eq_refl). congruence.
    + intros i. specialize (R (TypeAt i)). simpl in R. specialize (R _ _ _ _ Logic.I eq_refl eq_refl).
      rewrite !entry_of in R. apply result_of_option. auto.
    + intros i. specialize (R (ValueAt i)). simpl in R. specialize (R _ _ _ _ Logic.I eq_refl eq_refl).
      rewrite !entry_of in R. apply result_of_option. auto.
    + intros i. specialize (R (KnownAt i)). simpl in R. specialize (R _ _ _ _ Logic.I eq_refl eq_refl).
      rewrite !entry_of in R. apply result_of_option. auto.
  - intros c. specialize (R (InForce c)). simpl in R. specialize (R _ _ _ _ Logic.I eq_refl eq_refl).
    unfold inforce. inversion R as [R'].
    destruct (find (forces s) c) as [[]|], (find (forces t) c) as [[]|]; simpl in R'; congruence.
Qed.

End Separate.

(* Any system that behaves as the design keeps, after two histories that
   leave it in one state, stores the readings cannot tell apart. *)
Record system := System {
  inner : Type;
  start : inner;
  runs : (nat -> prog) -> (nat -> declared) -> inner -> prog -> outcome -> inner -> Prop;
}.

Section Forced.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Hypothesis holds_itself : forall f a, improve f a a = Some a.
Hypothesis antisymmetric : forall f a b, improve f a b = Some b -> improve f b a = Some a -> a = b.
Variable S : system.

Inductive reached : inner S -> state -> Prop :=
  | reached_start : reached (start S) (State [] [0] [] [] [] [] [])
  | reached_step rule declare p o a s a1 s1 :
      reached a s -> runs S rule declare a p o a1 -> run improve final cells_of rule declare s p o s1 -> reached a1 s1.

Definition meets : Prop :=
  forall a s, reached a s -> forall rule declare p o,
  (exists a1, runs S rule declare a p o a1) <-> (exists s1, run improve final cells_of rule declare s p o s1).

Theorem state_is_forced :
  meets -> forall a s1 s2, reached a s1 -> reached a s2 ->
  (forall f, find (facts s1) f = find (facts s2) f) /\ seen_place s1 = seen_place s2 /\ scope s1 = scope s2 /\
  (forall c, inforce s1 c = inforce s2 c).
Proof.
  intros M a s1 s2 R1 R2. apply (readings_separate_store improve final cells_of holds_itself antisymmetric).
  - intros rule declare p o t1 H.
    destruct (proj2 (M a s1 R1 rule declare p o) (ex_intro _ t1 H)) as [a1 Ha].
    exact (proj1 (M a s2 R2 rule declare p o) (ex_intro _ a1 Ha)).
  - intros rule declare p o t1 H.
    destruct (proj2 (M a s2 R2 rule declare p o) (ex_intro _ t1 H)) as [a1 Ha].
    exact (proj1 (M a s1 R1 rule declare p o) (ex_intro _ a1 Ha)).
Qed.

End Forced.
