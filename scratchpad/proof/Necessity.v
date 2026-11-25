(* What breaks where a part of the engine is taken out, each over a small
   model of its own. A small model states what any system must do, so it
   holds of Engine.v too; README.md's table names the part each serves.
   Each is proved beside its statement, as `name_holds`. *)
From Stdlib Require Import List Arith Bool PeanoNat Permutation.
Import ListNotations.

(* ------------------------------------------------------------ the value told first *)

(* A read that answers with the value told first, of a class, of a hole's
   heads, or of the conflicts met, is no function of what was told: two
   orders of the same tells read two answers. This is what goes with
   `Leads`, with a second head in a class (which the tell meets as
   unequal), and with an error
   taken as the first conflict a run meets. *)
Definition order_free {A B} (r : list A -> B) : Prop := forall l l', Permutation l l' -> r l = r l'.
Definition told_first_follows_the_order : Prop :=
  forall (A : Type) (a b : A), a <> b -> ~ order_free (@hd_error A).
Theorem told_first_follows_the_order_holds : told_first_follows_the_order.
Proof. intros A a b D F. apply D. specialize (F [a; b] [b; a] (perm_swap _ _ _)). cbn in F. congruence. Qed.

(* The least by an order the data fixes is a function of what was told.
   This is the order of choices (stage, place, structure), the value a
   class with no head settles at, and the error among the roots. *)
Definition least_of {A} (lt : A -> A -> bool) (l : list A) : option A :=
  fold_left (fun acc x => match acc with Some y => if lt x y then Some x else acc | None => Some x end) l None.
Definition strict_total {A} (lt : A -> A -> bool) : Prop :=
  (forall a, lt a a = false) /\
  (forall a b c, lt a b = true -> lt b c = true -> lt a c = true) /\
  (forall a b, lt a b = false -> lt b a = false -> a = b).
Definition least_is_order_free : Prop :=
  forall (A : Type) (lt : A -> A -> bool), strict_total lt -> order_free (least_of lt).

(* The fold keeps the least of everything it has seen. *)
Lemma least_of_keeps_the_least {A} (lt : A -> A -> bool) : strict_total lt ->
  forall l m, exists r,
    fold_left (fun acc x => match acc with Some y => if lt x y then Some x else acc | None => Some x end) l (Some m) = Some r /\
    (r = m \/ In r l) /\ (forall y, y = m \/ In y l -> lt y r = false).
Proof.
  intros (Hirr & Htr & Htot). induction l as [|x l IH]; intros m; simpl.
  - exists m. split; [reflexivity|]. split; [now left|]. intros y [Hy|[]]. subst y. apply Hirr.
  - destruct (lt x m) eqn:Exm.
    + destruct (IH x) as (r & Hr & Hin & Hmin). exists r. split; [exact Hr|]. split.
      * destruct Hin as [Hin|Hin]; [subst r; right; now left | right; now right].
      * intros y [Hy|[Hy|Hy]]; [subst y | subst y |].
        -- destruct (lt m r) eqn:E; [|reflexivity]. exfalso.
           pose proof (Hmin x (or_introl eq_refl)) as Hx. now rewrite (Htr x m r Exm E) in Hx.
        -- apply Hmin; now left.
        -- apply Hmin; now right.
    + destruct (IH m) as (r & Hr & Hin & Hmin). exists r. split; [exact Hr|]. split.
      * destruct Hin as [Hin|Hin]; [now left | right; now right].
      * intros y [Hy|[Hy|Hy]]; [subst y | subst y |].
        -- apply Hmin; now left.
        -- destruct (lt x r) eqn:E; [|reflexivity]. exfalso.
           destruct (lt r m) eqn:Erm.
           ++ rewrite (Htr x r m E Erm) in Exm. discriminate.
           ++ assert (r = m) as Heq by (apply Htot; [exact Erm | apply Hmin; now left]).
              subst r. congruence.
        -- apply Hmin; now right.
Qed.

Theorem least_is_order_free_holds : least_is_order_free.
Proof.
  intros A lt Hs l l' P. pose proof Hs as (_ & _ & Htot).
  destruct l as [|x l].
  - apply Permutation_nil in P. now subst.
  - destruct l' as [|x' l']; [apply Permutation_sym, Permutation_nil in P; discriminate|].
    unfold least_of; simpl.
    destruct (least_of_keeps_the_least lt Hs l x) as (r & Hr & Hin & Hmin).
    destruct (least_of_keeps_the_least lt Hs l' x') as (r' & Hr' & Hin' & Hmin').
    rewrite Hr, Hr'. f_equal.
    assert (Hr_in : In r (x' :: l')).
    { apply (Permutation_in r P). destruct Hin as [Hin|Hin]; [subst r; now left | now right]. }
    assert (Hr'_in : In r' (x :: l)).
    { apply (Permutation_in r' (Permutation_sym P)). destruct Hin' as [Hin'|Hin']; [subst r'; now left | now right]. }
    apply Htot.
    + apply Hmin'. destruct Hr_in as [Hy|Hy]; [left; now subst | now right].
    + apply Hmin. destruct Hr'_in as [Hy|Hy]; [left; now subst | now right].
Qed.

(* An order by number of creation is not: numbers follow the schedule. *)
Definition numbered {A} (schedule : list A) : list (nat * A) := combine (seq 0 (length schedule)) schedule.
Definition first_made {A} (schedule : list A) : option A :=
  option_map snd (least_of (fun x y => Nat.ltb (fst x) (fst y)) (numbered schedule)).
Definition creation_follows_the_schedule : Prop :=
  forall (A : Type) (a b : A), a <> b -> ~ order_free (@first_made A).
Theorem creation_follows_the_schedule_holds : creation_follows_the_schedule.
Proof. intros A a b D F. apply D. specialize (F [a; b] [b; a] (perm_swap _ _ _)). cbn in F. congruence. Qed.

(* ------------------------------------------------------------ a reading that waits *)

(* The unifier's reading: peek a hole's head and go on, or answer. *)
Section Reading.
Definition store := nat -> option nat.
Definition grows (st st' : store) : Prop := forall h v, st h = Some v -> st' h = Some v.

(* The design's body: past a hole found open it may peek more, but can
   only give `Blocked` with the holes it found open. *)
Inductive body := Answers (r : nat) | Peeks (h : nat) (on_head : nat -> body) (on_open : still)
with still := Blocked | StillPeeks (h : nat) (on_head : nat -> still) (on_open : still).

(* As a program of threshold reads: a peek that finds a hole open waits
   there, in place. *)
Inductive reading := Answer (r : nat) | Peek (h : nat) (next : nat -> reading).

Fixpoint as_reading (b : body) : reading :=
  match b with Answers r => Answer r | Peeks h on_head _ => Peek h (fun v => as_reading (on_head v)) end.

Fixpoint blocked_on (st : store) (b : still) : list nat :=
  match b with
  | Blocked => []
  | StillPeeks h on_head on_open => match st h with Some v => blocked_on st (on_head v) | None => h :: blocked_on st on_open end
  end.
Fixpoint run_body (st : store) (b : body) : nat + list nat :=
  match b with
  | Answers r => inl r
  | Peeks h on_head on_open => match st h with Some v => run_body st (on_head v) | None => inr (h :: blocked_on st on_open) end
  end.
Fixpoint run_reading (st : store) (r : reading) : nat + nat :=
  match r with
  | Answer a => inl a
  | Peek h next => match st h with Some v => run_reading st (next v) | None => inr h end
  end.

(* No answer comes while the first hole found open stays open: waking on
   any other is waking for nothing. *)
Definition no_answer_while_the_first_is_open : Prop :=
  forall st st' b h hs, grows st st' -> run_body st b = inr (h :: hs) -> st' h = None ->
    exists hs', run_body st' b = inr (h :: hs').
Theorem no_answer_while_the_first_is_open_holds : no_answer_while_the_first_is_open.
Proof.
  intros st st' b h hs G. revert hs. induction b as [r | h0 on_head IH on_open]; cbn; intros hs R O.
  - discriminate.
  - destruct (st h0) as [v|] eqn:E.
    + rewrite (G _ _ E). exact (IH v hs R O).
    + injection R as <- _. rewrite O. eauto.
Qed.

(* So a read that waits in place on the first open hole answers what the
   body answers, at every store, and is blocked where it is, on the first
   hole it found open: `any_filled` and the re-run of `stable` add
   nothing a threshold read lacks. *)
Definition waiting_on_the_first_is_enough : Prop :=
  forall st b,
    match run_body st b with
    | inl a => run_reading st (as_reading b) = inl a
    | inr (h :: _) => run_reading st (as_reading b) = inr h
    | inr [] => False
    end.
Theorem waiting_on_the_first_is_enough_holds : waiting_on_the_first_is_enough.
Proof.
  intros st b. induction b as [r | h on_head IH on_open]; cbn; [reflexivity |].
  destruct (st h); [apply IH | reflexivity].
Qed.
End Reading.

(* ------------------------------------------------------------ choices at a barrier *)

(* Two defaults of one hole, each taken where the hole is open: the
   smallest pair of decisions that each read the other's absence. *)
Section Choices.
Inductive ending := Told (v : nat) | Conflicts.
Definition default (v : nat) (hole : option nat) : option nat := match hole with Some w => Some w | None => Some v end.
(* Both read the hole open at one barrier, and both tell it. *)
Definition at_once (v w : nat) : ending := if Nat.eqb v w then Told v else Conflicts.
(* One decision, propagation, then the next, which reads what the first
   caused. *)
Definition one_after_another (v w : nat) : ending :=
  match default w (default v None) with Some u => Told u | None => Conflicts end.

(* Take two at once, and a program with a good answer in every order of
   one at a time is refused. *)
Definition two_at_once_conflict : Prop :=
  forall v w, v <> w -> at_once v w = Conflicts /\ one_after_another v w = Told v /\ one_after_another w v = Told w.
Theorem two_at_once_conflict_holds : two_at_once_conflict.
Proof. intros v w D. unfold at_once. rewrite (proj2 (Nat.eqb_neq v w) D). auto. Qed.

(* Of two choices at one stage and place, which goes first changes the
   result: ties need an order, and `least_is_order_free` says which. *)
Definition ties_need_an_order : Prop :=
  forall v w, v <> w -> one_after_another v w <> one_after_another w v.
Theorem ties_need_an_order_holds : ties_need_an_order.
Proof. intros v w D E. cbn in E. congruence. Qed.

(* A set that a later choice adds to, frozen before the choice runs,
   moves after it: freezing comes after every choice. *)
Definition frozen_before (later : list nat) (told : list nat) : list nat * list nat := (told, later ++ told).
Definition freeze_before_a_choice_moves_it : Prop :=
  forall x told, ~ In x told -> fst (frozen_before [x] told) <> snd (frozen_before [x] told).
Theorem freeze_before_a_choice_moves_it_holds : freeze_before_a_choice_moves_it.
Proof. intros x told _ E. apply (f_equal (@length nat)) in E. exact (Nat.neq_succ_diag_r _ E). Qed.

(* Candidates tried in order, each in a trial: where a candidate's own
   later choices find no answer, only a trial kept once they are taken
   lets the next candidate be tried. *)
Definition first_that_works (works : nat -> bool) (candidates : list nat) : bool := existsb works candidates.
Definition first_kept_at_once (works : nat -> bool) (candidates : list nat) : bool :=
  match candidates with c :: _ => works c | [] => false end.
Definition holds_to_end_is_needed : Prop :=
  exists works candidates, first_that_works works candidates = true /\ first_kept_at_once works candidates = false.
Theorem holds_to_end_is_needed_holds : holds_to_end_is_needed.
Proof. exists (Nat.eqb 1), [0; 1]. split; reflexivity. Qed.
End Choices.

(* ------------------------------------------------------------ the imitation *)

(* Values as terms of heads over parts, and the equalities a set of
   equations gives where a head over parts is one with another exactly
   where their parts are. *)
Section Closure.
Variable term head : Type.
Variable node : head -> list term -> term.

Inductive same (E : list (term * term)) : term -> term -> Prop :=
  | same_told a b : In (a, b) E -> same E a b
  | same_itself a : same E a a
  | same_back a b : same E a b -> same E b a
  | same_through a b c : same E a b -> same E b c -> same E a c
  | same_parts h xs ys : length xs = length ys ->
      (forall i x y, nth_error xs i = Some x -> nth_error ys i = Some y -> same E x y) -> same E (node h xs) (node h ys)
  | same_apart h xs ys i x y : same E (node h xs) (node h ys) -> nth_error xs i = Some x -> nth_error ys i = Some y -> same E x y.

(* Each value of a class equated with the imitation alone gives every
   equality that equating every pair gives. *)
Definition through_the_imitation_closes_like_pairs : Prop :=
  forall i vs a b, same (map (fun v => (i, v)) vs) a b <-> same (list_prod (i :: vs) (i :: vs)) a b.

(* What one set of equations gives, a set that gives each of them gives. *)
Lemma same_within E E' : (forall a b, In (a, b) E -> same E' a b) -> forall a b, same E a b -> same E' a b.
Proof.
  intros W a b S. induction S as [a b T | a | a b _ IH | a b c _ IH1 _ IH2 | h xs ys L _ IH | h xs ys i x y _ IH X Y].
  - exact (W a b T).
  - apply same_itself.
  - exact (same_back _ _ _ IH).
  - exact (same_through _ _ _ _ IH1 IH2).
  - exact (same_parts _ _ _ _ L IH).
  - exact (same_apart _ _ _ _ _ _ _ IH X Y).
Qed.

Theorem through_the_imitation_closes_like_pairs_holds : through_the_imitation_closes_like_pairs.
Proof.
  intros i vs a b. split; apply same_within; intros x y T.
  - apply same_told. apply in_map_iff in T as (v & E & V). injection E as <- <-.
    apply in_prod; [left | right]; auto.
  - apply in_prod_iff in T as [X Y].
    assert (I : forall z, In z (i :: vs) -> same (map (fun v => (i, v)) vs) i z).
    { intros z [<- | Z]; [apply same_itself | apply same_told, in_map_iff; eauto]. }
    exact (same_through _ _ _ _ (same_back _ _ _ (I x X)) (I y Y)).
Qed.

End Closure.

(* The fewest equations a class takes: n values joined into one class,
   with nothing taken apart, need n - 1. With the imitation, a class of n
   values told takes n; every pair takes n (n - 1) / 2. *)
From Stdlib Require Import Lia.
Section Fewest.
Variable term : Type.
Inductive joined (E : list (term * term)) : term -> term -> Prop :=
  | joined_told a b : In (a, b) E -> joined E a b
  | joined_itself a : joined E a a
  | joined_back a b : joined E a b -> joined E b a
  | joined_through a b c : joined E a b -> joined E b c -> joined E a c.
Definition one_equation_per_value_is_least : Prop :=
  forall E vs, NoDup vs -> (forall a b, In a vs -> In b vs -> joined E a b) -> pred (length vs) <= length E.

Lemma joined_none a b : joined [] a b -> a = b.
Proof. induction 1 as [a b T | | | ]; [destruct T | | |]; congruence. Qed.

(* An equation more joins what the others joined, or two classes through
   its two sides. *)
Lemma joined_one_more p q E a b : joined ((p, q) :: E) a b ->
  joined E a b \/ (joined E a p /\ joined E q b) \/ (joined E a q /\ joined E p b).
Proof.
  induction 1 as [a b T | a | a b _ IH | a b c _ IH1 _ IH2].
  - destruct T as [T | T]; [injection T as <- <-; right; left; split; apply joined_itself | left; apply joined_told, T].
  - left. apply joined_itself.
  - destruct IH as [J | [[J K] | [J K]]]; [left | right; right | right; left]; eauto using joined.
  - destruct IH1 as [J | [[J K] | [J K]]], IH2 as [J' | [[J' K'] | [J' K']]]; eauto 7 using joined.
Qed.

(* Classes among the values: some of them, no two joined, and fewer by at
   most one for each equation. Which value an equation's side reaches is
   not decided over any type of terms, so the classes are found under a
   double negation; the count they bound is a number, decided. *)
Lemma apart_values E vs : NoDup vs -> ~ ~ exists ws,
  incl ws vs /\ NoDup ws /\ (forall a b, In a ws -> In b ws -> joined E a b -> a = b) /\
  length vs <= length ws + length E.
Proof.
  intros D. induction E as [| [p q] E IH]; intros K.
  - apply K. exists vs. split; [apply incl_refl | split; [exact D | split]].
    + intros a b _ _. apply joined_none.
    + rewrite Nat.add_0_r. apply le_n.
  - apply IH. intros (ws & I & N & P & L).
    assert (M : ~ ~ ((exists y, In y ws /\ joined E y q) \/ ~ exists y, In y ws /\ joined E y q)) by tauto.
    apply M. intros [(y & Y & J) | Q]; apply K.
    + apply in_split in Y as (l1 & l2 & ->).
      pose proof (NoDup_remove_2 _ _ _ N) as Out.
      exists (l1 ++ l2). repeat split.
      * intros z Z. apply I, in_or_app. apply in_app_or in Z as [Z | Z]; auto using in_cons.
      * exact (NoDup_remove_1 _ _ _ N).
      * assert (W : forall z, In z (l1 ++ l2) -> In z (l1 ++ y :: l2)).
        { intros z Z. apply in_or_app. apply in_app_or in Z as [Z | Z]; auto using in_cons. }
        assert (Y' : In y (l1 ++ y :: l2)) by (apply in_or_app; right; left; reflexivity).
        intros a b A B G. apply joined_one_more in G as [G | [[_ G] | [G _]]].
        -- exact (P a b (W a A) (W b B) G).
        -- exfalso. apply Out. replace y with b; [exact B |].
           apply P; auto. eapply joined_through; [apply joined_back, G | apply joined_back, J].
        -- exfalso. apply Out. replace y with a; [exact A |].
           apply P; auto. eapply joined_through; [apply G | apply joined_back, J].
      * rewrite length_app in *. cbn in *. lia.
    + exists ws. repeat split; auto.
      * intros a b A B G. apply joined_one_more in G as [G | [[_ G] | [G _]]].
        -- exact (P a b A B G).
        -- exfalso. apply Q. exists b. split; [exact B | apply joined_back, G].
        -- exfalso. apply Q. exists a. split; [exact A | exact G].
      * cbn. lia.
Qed.

Theorem one_equation_per_value_is_least_holds : one_equation_per_value_is_least.
Proof.
  intros E vs D All. destruct (le_dec (pred (length vs)) (length E)) as [Le | Gt]; [exact Le |].
  exfalso. apply (apart_values E vs D). intros (ws & I & N & P & L). apply Gt.
  assert (One : length ws <= 1).
  { destruct ws as [| x [| y r]]; cbn; [auto | auto |]. exfalso.
    assert (x = y) as <- by (apply P; cbn; auto; apply All; apply I; cbn; auto).
    inversion N as [| ? ? Out]. apply Out. left. reflexivity. }
  lia.
Qed.
End Fewest.
