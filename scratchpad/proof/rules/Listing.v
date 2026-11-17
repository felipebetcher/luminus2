(* The order of the listing.

   - `one_listing_free`: for a question of law `One`, any two orders of
     one listing give one rule, the same program, where the build refuses
     two rules of `One` with one key: the question, the pattern, and
     whether it is guarded. Precision and the guard choose; the listing
     never does.
   - `same_key_first_answers`: two rules with one key, in either order,
     each answer when listed first. So the pairs the build refuses are
     exactly the pairs for which the order would choose.
   - `every_depends_on_order`, `every_stop_depends_on_order`: under
     `Every`, rules run in turn, each seeing what the ones before told,
     and the first that does not answer stops the rest, as the engine
     does today. Then the order of the listing changes the answer, for
     every join of answers, order-free or not: a rule that waits on a
     fact an earlier rule tells answers in one order and waits in the
     other; a rule that refuses and one that waits give a refusal in one
     order and a wait in the other.
   - `outcomes_order_free`: where each rule's outcome is found apart from
     the others, a refusal is above a wait, a wait on the least fact above
     the others, and answers join, the outcome of the question is the
     same in every order, given a join that is free of order. The store
     the rules' tells leave is the same in every order by Wakes.v
     (`every_order_ends_alike`), where the rules are run as checks that
     wait in place, as a check is. *)
From Stdlib Require Import List Arith Lia Bool Permutation.
From Proof Require Import Model Laws Runs Features.
Import ListNotations.
Set Warnings "-notation-for-abbreviation".

Section Listing.
Variable join : nat -> nat -> option nat.
Variable name_of : nat -> nat.
Variable shape_of : nat -> nat * nat.
Variable law_of : nat -> law.
Variable otherwise : nat -> prog.
Variable combine : nat -> nat -> nat -> option nat.

Notation named := (named name_of shape_of).
Notation rule_of := (rule_of name_of shape_of law_of otherwise combine).
Notation chain := (chain otherwise).
Notation by_precision := by_precision.

(* What the build compares: two rules of `One` with one key are refused. *)
Definition key (r : rule) := (answers r, pattern_of r, match guard r with Some _ => true | None => false end).

Definition is_one (r : rule) := match law_of (answers r) with One => true | Every => false end.

Definition accepted (l : list rule) := NoDup (map key (filter is_one l)).

(* ------------------------------------------------------------ lemmas *)

Lemma nodup_map_filter {A B} (f : A -> B) g l : NoDup (map f l) -> NoDup (map f (filter g l)).
Proof.
  induction l as [|x l IH]; simpl; auto. intros N. inversion N; subst.
  destruct (g x); simpl; auto. constructor; auto.
  intros I. apply in_map_iff in I. destruct I as [y [E I]]. apply filter_In in I.
  apply H1. rewrite <- E. apply in_map. tauto.
Qed.

Lemma filter_within {A} (f g : A -> bool) l :
  (forall x, In x l -> f x = true -> g x = true) -> filter f l = filter f (filter g l).
Proof.
  induction l as [|x l IH]; simpl; auto. intros H.
  assert (IH' := IH (fun y I => H y (or_intror I))).
  destruct (f x) eqn:e.
  - rewrite (H x (or_introl eq_refl) e). simpl. rewrite e. f_equal. auto.
  - destruct (g x); simpl; [rewrite e |]; auto.
Qed.

Lemma one_key {A B} (f : A -> B) l :
  NoDup (map f l) -> (forall x y, In x l -> In y l -> f x = f y) -> length l <= 1.
Proof.
  destruct l as [|x [|y l]]; simpl; try lia. intros N E. inversion N; subst.
  exfalso. apply H1. rewrite (E x y); simpl; auto.
Qed.

Lemma short_permutation {A} (l l' : list A) : Permutation l l' -> length l <= 1 -> l = l'.
Proof.
  intros P L. destruct l as [|x [|y l]]; simpl in L; try lia.
  - symmetry. apply Permutation_nil. auto.
  - symmetry. apply Permutation_length_1_inv. auto.
Qed.

Lemma rank_parts r1 r2 :
  rank r1 = rank r2 ->
  precision (pattern_of r1) = precision (pattern_of r2) /\
  (match guard r1 with Some _ => true | None => false end) = (match guard r2 with Some _ => true | None => false end).
Proof. unfold rank. destruct (guard r1), (guard r2); intros; split; auto; lia. Qed.

(* Of a question of `One`, at each rank at most one rule names it. *)
Lemma one_at_rank l q n :
  accepted l -> law_of (name_of q) = One -> length (at_rank n (named l q)) <= 1.
Proof.
  intros A L.
  assert (W : named l q = filter (fun r => names_question name_of shape_of r q) (filter is_one l)).
  { apply filter_within. intros r _ N. unfold names_question in N. apply andb_true_iff in N. destruct N as [E _].
    apply Nat.eqb_eq in E. unfold is_one. rewrite E, L. auto. }
  apply (one_key key).
  - unfold at_rank. rewrite W. do 2 apply nodup_map_filter. auto.
  - intros x y Ix Iy. unfold at_rank in *. apply filter_In in Ix, Iy. destruct Ix as [Ix Rx], Iy as [Iy Ry].
    apply Nat.eqb_eq in Rx, Ry. destruct (rank_parts x y) as [P G]; [congruence |].
    unfold named, Features.named in Ix, Iy. apply filter_In in Ix, Iy. destruct Ix as [_ Nx], Iy as [_ Ny].
    unfold names_question in Nx, Ny. apply andb_true_iff in Nx, Ny. destruct Nx as [Ex Nx], Ny as [Ey Ny].
    apply Nat.eqb_eq in Ex, Ey. unfold key. rewrite G, (same_precision_same_pattern _ _ _ Nx Ny P). congruence.
Qed.

(* ------------------------------------------------- `One` is listing-free *)

Theorem one_listing_free l l' q :
  Permutation l l' -> accepted l -> law_of (name_of q) = One -> rule_of l q = rule_of l' q.
Proof.
  intros P A L. unfold Features.rule_of. rewrite L. f_equal.
  unfold Features.by_precision. induction ranks as [|n ns IH]; simpl; auto. f_equal; auto.
  apply short_permutation; [| apply one_at_rank; auto].
  unfold at_rank. apply perm_filter. unfold Features.named. apply perm_filter. auto.
Qed.

Lemma by_precision_pair r1 r2 : rank r1 = rank r2 -> by_precision [r1; r2] = [r1; r2].
Proof.
  intros R. unfold Features.by_precision, at_rank, ranks. cbn [flat_map filter app]. rewrite <- R.
  assert (B : rank r1 <= 7) by (unfold rank; destruct (pattern_of r1), (guard r1); simpl; lia).
  destruct (rank r1) as [|[|[|[|[|[|[|[|k]]]]]]]]; cbn; auto; exfalso; lia.
Qed.

(* Two rules with one key: whichever is listed first answers. *)
Theorem same_key_first_answers r1 r2 q :
  key r1 = key r2 -> names_question name_of shape_of r1 q = true ->
  law_of (name_of q) = One ->
  rule_of [r1; r2] q = guarded r1 q (guarded r2 q (otherwise q)) /\
  rule_of [r2; r1] q = guarded r2 q (guarded r1 q (otherwise q)).
Proof.
  intros K N L. unfold key in K. inversion K as [[E P G]].
  assert (N2 : names_question name_of shape_of r2 q = true) by (unfold names_question in *; rewrite <- E, <- P; auto).
  assert (R : rank r1 = rank r2) by (unfold rank; rewrite P; destruct (guard r1), (guard r2); simpl in G; congruence).
  unfold Features.rule_of, Features.named. rewrite L. cbn [filter]. rewrite N, N2.
  rewrite by_precision_pair, (by_precision_pair r2 r1); auto.
Qed.

(* ------------------------------------------- `Every`, run in sequence *)

Section Sequence.
Variables n q f : nat.
Hypothesis every : law_of n = Every.
Hypothesis name : name_of q = n.

(* One rule tells a fact; another reads it. *)
Definition teller := Rule n Any None (fun _ => Tell f 1 (fun _ => Ret (Ok 1))).
Definition reader := Rule n Any None (fun _ => Ask (Fact f) (fun x => match x with Ok _ => Ret (Ok 1) | e => Ret e end)).

Definition ask_q := Ask (Ruled q) (fun x => Ret x).

Lemma every_listing l : (forall r, In r l -> answers r = n /\ pattern_of r = Any) -> rule_of l q = every_chain name_of otherwise combine l q None.
Proof.
  intros H. unfold Features.rule_of. rewrite name, every. f_equal. unfold Features.named.
  induction l as [|r l IH]; simpl; auto. destruct (H r (or_introl eq_refl)) as [E P].
  assert (Nr : names_question name_of shape_of r q = true)
    by (unfold names_question; rewrite E, P, name, Nat.eqb_refl; reflexivity).
  rewrite Nr. f_equal. apply IH. intros. apply H. right. auto.
Qed.

Theorem every_depends_on_order s :
  find (facts s) f = None -> ~ In q (open s) ->
  exists r1 s1 s2,
    run join (rule_of [teller; reader]) s ask_q r1 s1 /\ r1 <> Waits f /\
    run join (rule_of [reader; teller]) s ask_q (Waits f) s2.
Proof.
  intros F O.
  assert (Lt : rule_of [teller; reader] q = every_chain name_of otherwise combine [teller; reader] q None)
    by (apply every_listing; simpl; intros r [<-|[<-|[]]]; auto).
  assert (Lr : rule_of [reader; teller] q = every_chain name_of otherwise combine [reader; teller] q None)
    by (apply every_listing; simpl; intros r [<-|[<-|[]]]; auto).
  destruct (combine (name_of q) 1 1) as [u|] eqn:C; [exists (Ok u) | exists Wrong]; do 2 eexists;
    (split; [| split; [discriminate |]]).
  1, 3: eapply run_ask; [apply asked_ruled; [exact O |] | constructor];
    rewrite Lt; cbn [every_chain bind teller reader body guard];
    eapply run_tell; [unfold tell_fact; simpl; rewrite F; reflexivity |];
    eapply run_ask; [apply asked_here; simpl; rewrite Nat.eqb_refl; reflexivity |];
    cbn; rewrite C; constructor.
  all: eapply run_ask; [apply asked_ruled; [exact O |] | constructor];
    rewrite Lr; cbn [every_chain bind teller reader body guard];
    eapply run_ask; [apply asked_here; simpl; rewrite F; reflexivity |]; constructor.
Qed.

(* One rule refuses; another waits. *)
Definition refuser := Rule n Any None (fun _ => Ret Wrong).
Definition waiter := Rule n Any None (fun _ => Ret (Waits f)).

Theorem every_stop_depends_on_order s :
  ~ In q (open s) ->
  exists s1 s2,
    run join (rule_of [refuser; waiter]) s ask_q Wrong s1 /\
    run join (rule_of [waiter; refuser]) s ask_q (Waits f) s2.
Proof.
  intros O.
  assert (L1 : rule_of [refuser; waiter] q = every_chain name_of otherwise combine [refuser; waiter] q None)
    by (apply every_listing; simpl; intros r [<-|[<-|[]]]; auto).
  assert (L2 : rule_of [waiter; refuser] q = every_chain name_of otherwise combine [waiter; refuser] q None)
    by (apply every_listing; simpl; intros r [<-|[<-|[]]]; auto).
  do 2 eexists. split.
  - eapply run_ask; [apply asked_ruled; [exact O |] | constructor]. rewrite L1. cbn. constructor.
  - eapply run_ask; [apply asked_ruled; [exact O |] | constructor]. rewrite L2. cbn. constructor.
Qed.

End Sequence.

(* ---------------------------------------- outcomes found apart, combined *)

Section Outcomes.
Variable j : nat -> nat -> nat.
Hypothesis j_comm : forall a b, j a b = j b a.
Hypothesis j_assoc : forall a b c, j (j a b) c = j a (j b c).

(* A refusal is above a wait, a wait on the least fact above another
   wait, and two answers join. *)
Definition outcome (x y : result) : result :=
  match x, y with
  | Wrong, _ | _, Wrong => Wrong
  | Waits a, Waits b => Waits (Nat.min a b)
  | Waits a, _ => Waits a
  | _, Waits b => Waits b
  | Ok a, Ok b => Ok (j a b)
  end.

Lemma outcome_comm x y : outcome x y = outcome y x.
Proof. destruct x, y; simpl; auto; f_equal; auto; lia. Qed.

Lemma outcome_assoc x y z : outcome (outcome x y) z = outcome x (outcome y z).
Proof. destruct x, y, z; simpl; auto; f_equal; auto; lia. Qed.

Theorem outcomes_order_free x l l' :
  Permutation l l' -> fold_left outcome l x = fold_left outcome l' x.
Proof.
  intros P. revert x. induction P; intros x0; simpl; auto.
  - rewrite !outcome_assoc, (outcome_comm y x). auto.
  - rewrite IHP1. auto.
Qed.

End Outcomes.

End Listing.
