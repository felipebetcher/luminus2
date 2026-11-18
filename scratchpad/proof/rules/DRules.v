(* The choice of rule over the design, and a feature is an extension.

   Design.v leaves `rule` abstract: a function of what a guard may see
   (each fact's final answer) and of the question. Here it is made from a
   listing of features, once (`rule_of`): the rules that name the
   question and whose guard is told stand; under `One` the one first by
   rank answers (precision, then a guarded rule above an unguarded one,
   Listing.v), and where none stands the question is refused; under
   `Every` the engine runs those that stand (`every`): a veto as a check
   of a question its feature owns, a contribution checked with the
   join's unit and then asked and joined, as Design.v says; Listing.v
   and Wakes.v are why this is free of order.

   - `dispatch_equal`: a feature that leaves a question alone (each of
     its rules that names it is guarded by a fact of its own about it)
     changes no choice of rule for it, where the facts sealed hold none
     of the feature's.
   - `extension_design`: a run of the language without the feature that
     chooses rules only for questions the feature leaves alone and tells
     none of its facts, from a store that holds none, is a run of the
     language with it. The converse is the same theorem with the two
     languages exchanged.
   - `confined_leaves`: a confined feature leaves alone every question
     it does not own (Features.v). *)
From Stdlib Require Import List Arith Bool Lia Permutation.
From Proof Require Import Laws Design DCore DSimulate DTwo Lists.
Import ListNotations.

Section Rules.
Variable name_of : nat -> nat.
Variable shape_of : nat -> nat * nat.
Variable declare : nat -> declared.
(* How the engine runs the rules of an `Every` question: as checks. *)
Variable every : nat -> list prog -> prog.

Record drule := DRule { answers : nat; pattern_of : Laws.pattern; guard : option (nat -> nat); body : nat -> prog }.

Definition names_question (r : drule) (q : nat) : bool :=
  Nat.eqb (answers r) (name_of q) && names (pattern_of r) (shape_of q).

(* A rule stands for a question where it names it and its guard is told. *)
Definition stands (g : nat -> option nat) (q : nat) (r : drule) : bool :=
  names_question r q && match guard r with None => true | Some h => match g (h q) with Some _ => true | None => false end end.

Definition rank (r : drule) : nat :=
  2 * precision (pattern_of r) + match guard r with Some _ => 1 | None => 0 end.

Definition by_rank (l : list drule) := flat_map (fun n => filter (fun r => Nat.eqb (rank r) n) l) [7; 6; 5; 4; 3; 2; 1; 0].

Definition rule_of (l : list drule) (g : nat -> option nat) (q : nat) : prog :=
  match law_of (declare q) with
  | One => match by_rank (filter (stands g q) l) with r :: _ => body r q | [] => Ret (Refused 0) end
  | Every => every q (map (fun r => body r q) (filter (stands g q) l))
  end.

(* The engine's choice depends on the guards only through their values. *)
Lemma rule_of_ext l g g' q : (forall f, g f = g' f) -> rule_of l g q = rule_of l g' q.
Proof.
  intros E. unfold rule_of, stands. replace (filter _ l) with (filter (fun r => names_question r q &&
    match guard r with None => true | Some h => match g' (h q) with Some _ => true | None => false end end) l); auto.
  apply filter_ext. intros r. destruct (guard r); auto. rewrite E. auto.
Qed.

(* ------------------------------------------------------------- laws *)

(* What the build compares of two rules of `One`: the question, the
   pattern, and whether it is guarded. *)
Definition key (r : drule) := (answers r, pattern_of r, match guard r with Some _ => true | None => false end).

Lemma rank_parts r1 r2 :
  rank r1 = rank r2 ->
  precision (pattern_of r1) = precision (pattern_of r2) /\
  (match guard r1 with Some _ => true | None => false end) = (match guard r2 with Some _ => true | None => false end).
Proof. unfold rank. destruct (guard r1), (guard r2); intros; split; auto; lia. Qed.

Lemma stands_names g q r : stands g q r = true -> names_question r q = true.
Proof. unfold stands. intros S. apply andb_true_iff in S. tauto. Qed.

(* Where the build refuses two rules with one key, at most one rule of
   each rank stands for a question. *)
Theorem one_never_ambiguous_design l g q n :
  NoDup (map key (filter (fun r => names_question r q) l)) ->
  length (filter (fun r => Nat.eqb (rank r) n) (filter (stands g q) l)) <= 1.
Proof.
  intros D. apply (one_key key).
  - rewrite (filter_within (stands g q) (fun r => names_question r q) l); [| intros x _ Sx; apply (stands_names g q x Sx)].
    apply nodup_map_filter. apply (nodup_map_filter key (stands g q)). auto.
  - intros x y Ix Iy. apply filter_In in Ix, Iy. destruct Ix as [Ix Rx], Iy as [Iy Ry].
    apply Nat.eqb_eq in Rx, Ry. destruct (rank_parts x y) as [P G]; [congruence |].
    apply filter_In in Ix, Iy. destruct Ix as [_ Sx], Iy as [_ Sy].
    apply stands_names in Sx, Sy. unfold names_question in Sx, Sy.
    apply andb_true_iff in Sx, Sy. destruct Sx as [Ex Nx], Sy as [Ey Ny]. apply Nat.eqb_eq in Ex, Ey.
    unfold key. rewrite G, (same_precision_same_pattern _ _ _ Nx Ny P). congruence.
Qed.

(* Under `One`, two orders of a listing give one rule. *)
Theorem one_listing_free_design l l' g q :
  Permutation l l' -> NoDup (map key (filter (fun r => names_question r q) l)) ->
  law_of (declare q) = One -> rule_of l g q = rule_of l' g q.
Proof.
  intros P D L. unfold rule_of. rewrite L.
  replace (by_rank (filter (stands g q) l')) with (by_rank (filter (stands g q) l)); [reflexivity |].
  unfold by_rank. induction [7; 6; 5; 4; 3; 2; 1; 0] as [|n ns IH]; simpl; auto. f_equal; auto.
  apply short_permutation; [| apply one_never_ambiguous_design; auto].
  apply perm_filter. apply perm_filter. auto.
Qed.

Lemma rank_at_most r : rank r <= 7.
Proof. unfold rank. destruct (pattern_of r), (guard r); simpl; lia. Qed.

(* A more precise rule that stands is chosen over a less precise one: a
   rule that checks what it answers is passed over by a rule a feature
   adds for a narrower pattern, so what every answer must pass is the
   question's own (`passes`, Design.v), not a rule's. *)
Theorem more_precise_is_chosen r1 r2 g q :
  stands g q r1 = true -> stands g q r2 = true -> rank r1 < rank r2 -> law_of (declare q) = One ->
  rule_of [r1; r2] g q = body r2 q /\ rule_of [r2; r1] g q = body r2 q.
Proof.
  intros S1 S2 Lt L. unfold rule_of. rewrite L. cbn [filter]. rewrite S1, S2.
  pose proof (rank_at_most r2) as B. unfold by_rank. cbn [flat_map filter app].
  destruct (rank r2) as [|[|[|[|[|[|[|[|k]]]]]]]]; try lia;
    destruct (rank r1) as [|[|[|[|[|[|[|[|j]]]]]]]]; try lia; split; reflexivity.
Qed.

(* ----------------------------------------------------------- features *)

Record dfeature := DFeature {
  own_kind : nat -> bool;
  own_question : nat -> bool;
  own_fact : nat -> Prop;
  rules : list drule;
}.

Definition leaves (F : dfeature) (q : nat) :=
  forall r, In r (rules F) -> names_question r q = true -> exists h, guard r = Some h /\ own_fact F (h q).

Lemma declined F g q l :
  (forall r, In r l -> names_question r q = true -> exists h, guard r = Some h /\ own_fact F (h q)) ->
  (forall f, own_fact F f -> g f = None) -> filter (stands g q) l = [].
Proof.
  intros Lv N. induction l as [|r l IH]; simpl; auto.
  unfold stands at 1. destruct (names_question r q) eqn:Nq; simpl.
  - destruct (Lv r (or_introl eq_refl) Nq) as [h [G O]]. rewrite G, (N _ O). simpl.
    apply IH. intros. apply Lv; auto. right. auto.
  - apply IH. intros. apply Lv; auto. right. auto.
Qed.

Lemma dispatch_equal L F g q :
  leaves F q -> (forall f, own_fact F f -> g f = None) ->
  rule_of (L ++ rules F) g q = rule_of L g q.
Proof.
  intros Lv N. unfold rule_of. rewrite filter_app, (declined F g q (rules F) Lv N), app_nil_r. auto.
Qed.

(* A feature is confined where each of its rules answers a question it
   owns, names a kind it owns, or is guarded by a fact it owns. *)
Definition pattern_owns (F : dfeature) (p : pattern) : bool :=
  match p with
  | Both a b => own_kind F a || own_kind F b
  | Left a => own_kind F a
  | Right b => own_kind F b
  | Any => false
  end.

Definition confined (F : dfeature) :=
  forall r, In r (rules F) ->
  own_question F (answers r) = true \/ pattern_owns F (pattern_of r) = true \/
  exists h, guard r = Some h /\ forall q, own_fact F (h q).

Definition foreign (F : dfeature) (q : nat) :=
  own_question F (name_of q) = false /\
  own_kind F (fst (shape_of q)) = false /\ own_kind F (snd (shape_of q)) = false.

Lemma confined_leaves F q : confined F -> foreign F q -> leaves F q.
Proof.
  intros C [Qn [K1 K2]] r I N. unfold names_question in N. apply andb_true_iff in N. destruct N as [E N].
  apply Nat.eqb_eq in E. destruct (C r I) as [O|[O|[h [G O]]]]; eauto.
  - rewrite E in O. congruence.
  - exfalso. destruct (shape_of q) as [x y]. simpl in *.
    destruct (pattern_of r); simpl in *;
      [apply andb_true_iff in N; destruct N as [Na Nb]; apply Nat.eqb_eq in Na, Nb; subst; rewrite K1, K2 in O
      | apply Nat.eqb_eq in N; subst; rewrite K1 in O
      | apply Nat.eqb_eq in N; subst; rewrite K2 in O
      | ]; discriminate.
Qed.

(* --------------------------------------------- a feature is an extension *)

Section Extension.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variables (L : list drule) (F : dfeature).

Definition absent (s : state) := forall f, own_fact F f -> find (facts s) f = None.
Definition alike (s t : state) := s = t /\ absent s.
Definition its_own_untold (st : step) := match st with STell f _ => ~ own_fact F (fact_code f) | _ => True end.

Lemma reading_facts s q o s1 : reading improve final s q = Some (o, s1) -> facts s1 = facts s.
Proof. destruct q; simpl; intros e; inversion e; auto. Qed.

Lemma absent_tell s f v s1 : ~ own_fact F f -> absent s -> tell_fact improve s f v = Some s1 -> absent s1.
Proof.
  intros N A e g G. unfold tell_fact in e.
  destruct (find (facts s) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|];
    inversion e; subst; simpl; auto;
    (destruct (Nat.eqb g f) eqn:E; [apply Nat.eqb_eq in E; subst; contradiction | auto]).
Qed.

Lemma sealed_absent s : absent s -> forall f, own_fact F f -> sealed_facts final s f = None.
Proof. intros A f O. unfold sealed_facts. rewrite (A f O). auto. Qed.

(* Between two languages, one with the feature and one without, either
   way round: the run under the first is a run under the second, where
   it chooses rules only for questions the feature leaves alone and tells
   none of its facts. *)
Theorem runs_alike (first second : list drule) s p o s1 :
  (forall g q, leaves F q -> (forall f, own_fact F f -> g f = None) -> rule_of first g q = rule_of second g q) ->
  absent s ->
  (forall e, occurs_run improve final (rule_of first) declare s p e ->
     match e with Did st _ => its_own_untold st | Chose q _ => leaves F q end) ->
  run improve final (rule_of first) declare s p o s1 -> run improve final (rule_of second) declare s p o s1.
Proof.
  intros Eq A G H.
  destruct (simulate_two improve final (rule_of first) (rule_of second) declare its_own_untold alike) with
    (RP := @eq pending) (s := s) (p := p) (o := o) (s1 := s1) (t := s) as [t1 [H2 [<- _]]]; auto.
  - intros s0 t q o0 s2 [<- A0] _ e. exists s2. split; [auto |]. split; auto.
    intros f O. rewrite (reading_facts _ _ _ _ e). auto.
  - intros s0 t f v0 [<- _] _. auto.
  - intros s0 t f v [<- A0] N. destruct (tell_fact improve s0 (fact_code f) v) eqn:e; auto. split; auto. eapply absent_tell; eauto.
  - intros s0 t p0 [<- A0] _. destruct (enter p0 s0) eqn:e; auto. split; auto.
    destruct (enter_open _ _ _ e) as [_ [Fe _]]. intros f O. rewrite Fe. auto.
  - intros s0 t s2 t1 [<- _] [<- A1]. split; auto.
  - intros s0 t s2 t1 [<- _] [<- A1]. split; auto.
  - intros s0 t s2 t1 [<- A0] [<- _]. split; auto.
  - intros s0 t q us [<- _] _. auto.
  - intros s0 t v [<- A0]. split; auto.
  - intros s0 t q us v [<- _] _ _. auto.
  - intros s0 t k a [<- A0] _. split; auto.
  - intros s0 t s2 t1 [<- _] [<- A1]. split; auto.
  - intros s0 t q us a f [<- A0] _. split; auto.
  - intros s0 t s2 t1 k [<- _] [<- _]. destruct (kept_inside k (open s0) (waiting s2)); auto.
  - intros s0 t f [<- _]. apply Forall2_same.
  - intros s0 t [<- _]. apply Forall2_same.
  - intros s0 t c c' [<- A0] <-. repeat split; auto.
  - intros s0 t [<- A0]. split; auto.
  - intros s0 t s2 t1 [<- _] [<- A1]. split; auto.
  - intros c c' <-. auto.
  - intros e E. specialize (G e E). destruct e as [st s0|q s0]; simpl; auto.
    intros t [<- A0] _. apply Eq; auto. apply sealed_absent. auto.
  - split; auto.
Qed.

(* A run of the language without the feature is a run of the language
   with it. *)
Theorem extension_design s p o s1 :
  absent s ->
  (forall e, occurs_run improve final (rule_of L) declare s p e ->
     match e with Did st _ => its_own_untold st | Chose q _ => leaves F q end) ->
  run improve final (rule_of L) declare s p o s1 -> run improve final (rule_of (L ++ rules F)) declare s p o s1.
Proof. apply runs_alike. intros g q Lv N. symmetry. apply dispatch_equal; auto. Qed.

(* And a run of the language with it, under the same conditions on that
   run, is a run of the language without it. *)
Theorem extension_design_back s p o s1 :
  absent s ->
  (forall e, occurs_run improve final (rule_of (L ++ rules F)) declare s p e ->
     match e with Did st _ => its_own_untold st | Chose q _ => leaves F q end) ->
  run improve final (rule_of (L ++ rules F)) declare s p o s1 -> run improve final (rule_of L) declare s p o s1.
Proof. apply runs_alike. intros g q Lv N. apply dispatch_equal; auto. Qed.

End Extension.
End Rules.
