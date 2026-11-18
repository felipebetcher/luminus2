(* A run taken up again from a store with more facts.

   Under settling, a question refused or waiting while a check it kept
   still waits is run again when that check's fact is told, from a store
   that has more facts than the first time. The restriction and the
   relaxation compare one language that answered a question the first
   time with another that answers it again later; "both" compares two
   such. So they need: what a run does, it does again from a store with
   more facts (`persistence`), and a refusal stays a refusal.

   A store is below another (`below`) where each fact of the first is in
   the second at least as far up its join, and the rest of the state is
   the same.

   - `reading_later`: the engine's readings give, from a store below,
     what they gave: `AtLeast` and `Final` of a fact told only go up the
     join (a final answer goes nowhere), the scope and the contexts are
     the same.
   - `tell_later`: a tell that stood from a store stands from a store
     above it, or is refused there: the store above may hold a fact the
     tell conflicts with. Then the refusal is the tell's, and which tell
     is blamed is a matter of the order of telling, not of the verdict.

   `persistence` is the statement the settled theorems (rules/) need,
   and the one a check of the design needs to be a monotone check of
   Wakes.v; it is stated here, not proved. What it needs of rules besides
   the engine's readings is that a rule's choice does not change as more
   facts become final (`choice_stable`), which is what a guard reading
   only facts sealed before they can be read gives. Two things stand
   between the two lemmas above and it:
   - a check kept where it waits in the first store may be decided at
     once in the store above, so the two runs keep different checks, and
     agree only once the checks kept have run (simulation up to the
     checks kept);
   - a tell refused in the store above but not in the first: what follows
     the refusal is the same only where a refusal ends the rule (strict
     rules), and then the run above ends refused. *)
From Stdlib Require Import List Arith.
From Proof Require Import Design DCore.
Import ListNotations.

Section Later.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable rule : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.

(* How far up its join a fact is: `a` is below `b` where joining `b` into
   `a` gives `b`. *)
Definition up (f a b : nat) := improve f a b = Some b.
Hypothesis up_refl : forall f a, up f a a.
Hypothesis up_trans : forall f a b c, up f a b -> up f b c -> up f a c.
Hypothesis improve_up : forall f a b c, improve f a b = Some c -> up f a c.
Hypothesis improve_up_right : forall f a b c, improve f a b = Some c -> up f b c.
(* The join is the least above both. *)
Hypothesis improve_least : forall f a b c d, improve f a b = Some c -> up f a d -> up f b d -> up f c d.
(* A final answer is the top of its fact's join. *)
Hypothesis final_top : forall f a b, final f a = true -> up f a b -> b = a.
(* `at_least` reads the same order. *)
Hypothesis at_least_up : forall f v w, at_least improve f v w = true <-> up f v w.

Definition below (s t : state) :=
  improved up (facts s) (facts t) /\ cells s = cells t /\ scope s = scope t /\
  forces s = forces t /\ open s = open t /\ waiting s = waiting t.

Lemma below_refl s : below s s.
Proof. repeat split; auto. apply improved_refl. auto. Qed.

(* ------------------------------------------------- the readings again *)

Theorem reading_later s t q o s1 :
  below s t -> reading improve final s q = Some (o, s1) ->
  (forall f, o <> Stops (Waits f)) ->
  exists t1, reading improve final t q = Some (o, t1) /\ below s1 t1.
Proof.
  intros B R NW. pose proof B as [F (C & S & X & O & W)].
  destruct q as [f v|f|qq| |l|l|l|c|]; simpl in R |- *.
  - destruct (find (facts s) (fact_code f)) as [w|] eqn:E; [destruct (at_least improve (fact_code f) v w) eqn:A |];
      injection R as <- <-; try (exfalso; eapply NW; reflexivity).
    destruct (F (fact_code f) w E) as [w' [E' U]]. rewrite E'.
    assert (A' : at_least improve (fact_code f) v w' = true) by (apply at_least_up; apply at_least_up in A; eauto).
    rewrite A'. eexists. split; [reflexivity | exact B].
  - destruct (find (facts s) (fact_code f)) as [w|] eqn:E; [destruct (final (fact_code f) w) eqn:Fw |];
      injection R as <- <-; try (exfalso; eapply NW; reflexivity).
    destruct (F (fact_code f) w E) as [w' [E' U]]. rewrite E'. rewrite (final_top (fact_code f) w w' Fw U), Fw.
    eexists. split; [reflexivity | exact B].
  - discriminate.
  - injection R as <- <-. eexists. split; [rewrite <- S; reflexivity | exact B].
  - injection R as <- <-. eexists. split; [unfold entry; rewrite <- S; reflexivity | exact B].
  - injection R as <- <-. eexists. split; [unfold entry; rewrite <- S; reflexivity | exact B].
  - injection R as <- <-. eexists. split; [unfold entry; rewrite <- S; reflexivity | exact B].
  - injection R as <- <-. eexists. split; [rewrite <- X; reflexivity | exact B].
  - injection R as <- <-. eexists. split; [unfold maker; rewrite <- C, <- O; reflexivity |].
    repeat split; simpl; auto.
Qed.

(* ------------------------------------------------------ a tell again *)

(* After a tell, what holds of one fact holds of its join. *)
Lemma improved_tell (F G : list (nat * nat)) f u u' :
  improved up F G -> up f u u' -> improved up ((f, u) :: F) ((f, u') :: G).
Proof.
  intros I U g x E. simpl in E |- *. destruct (Nat.eqb g f) eqn:gf.
  - inversion E; subst. apply Nat.eqb_eq in gf. subst. eauto.
  - apply I. auto.
Qed.

Lemma improved_tell_left (F G : list (nat * nat)) f u w' :
  improved up F G -> find G f = Some w' -> up f u w' -> improved up ((f, u) :: F) G.
Proof.
  intros I E U g x Eg. simpl in Eg. destruct (Nat.eqb g f) eqn:gf.
  - inversion Eg; subst. apply Nat.eqb_eq in gf. subst. eauto.
  - apply I. auto.
Qed.

Lemma improved_tell_right (F G : list (nat * nat)) f u' :
  improved up F G -> (forall w, find F f = Some w -> up f w u') -> improved up F ((f, u') :: G).
Proof.
  intros I W g x Eg. simpl. destruct (Nat.eqb g f) eqn:gf.
  - apply Nat.eqb_eq in gf. subst. eauto.
  - apply I. auto.
Qed.

Theorem tell_later s t f v s1 :
  below s t -> tell_fact improve s f v = Some s1 ->
  tell_fact improve t f v = None \/ exists t1, tell_fact improve t f v = Some t1 /\ below s1 t1.
Proof.
  intros [F (C & S & X & O & W)] T. unfold tell_fact in *.
  assert (Fs : forall w u, find (facts s) f = Some w -> improve f w v = Some u ->
                 forall w', find (facts t) f = Some w' -> forall u', improve f w' v = Some u' -> up f u u').
  { intros w u Ew J w' Ew' u' J'. destruct (F f w Ew) as [w2 [E2 U2]]. rewrite Ew' in E2. inversion E2; subst.
    eapply improve_least; [exact J | eapply up_trans; [exact U2 | eapply improve_up; eauto] | eapply improve_up_right; eauto]. }
  destruct (find (facts t) f) as [w'|] eqn:Et.
  - destruct (improve f w' v) as [u'|] eqn:J'; [right | left; auto].
    assert (Hw' : forall w, find (facts s) f = Some w -> up f w u').
    { intros w Ew. destruct (F f w Ew) as [w2 [E2 U2]]. rewrite Et in E2. inversion E2; subst.
      eapply up_trans; [exact U2 | eapply improve_up; eauto]. }
    destruct (find (facts s) f) as [w|] eqn:Es.
    + destruct (improve f w v) as [u|] eqn:J; [| discriminate].
      pose proof (Fs w u eq_refl J w' eq_refl u' J') as Uu.
      destruct (Nat.eqb u' w') eqn:uw'; destruct (Nat.eqb u w) eqn:uw; injection T as <-;
        eexists; (split; [reflexivity |]); repeat split; simpl; auto.
      all: first [ apply improved_tell_right; [exact F | intros w0 E0; rewrite Es in E0; apply Hw'; exact E0]
                 | apply improved_tell; [exact F | exact Uu]
                 | apply Nat.eqb_eq in uw'; subst u'; exact (improved_tell_left _ _ f u w' F Et Uu) ].
    + injection T as <-. pose proof (improve_up_right _ _ _ _ J') as Uv.
      destruct (Nat.eqb u' w') eqn:uw'; eexists; (split; [reflexivity |]); repeat split; simpl; auto.
      all: first [ apply improved_tell; [exact F | exact Uv]
                 | apply Nat.eqb_eq in uw'; subst u'; exact (improved_tell_left _ _ f v w' F Et Uv) ].
  - right. destruct (find (facts s) f) as [w|] eqn:Es.
    + destruct (F f w Es) as [w2 [E2 _]]. congruence.
    + injection T as <-. eexists. split; [reflexivity |]. repeat split; simpl; auto.
      apply improved_tell; [exact F | apply up_refl].
Qed.

(* --------------------------------------------------------- the statement *)

(* A rule's choice does not change as more facts become final. *)
Definition choice_stable :=
  forall g g' q, (forall f v, g f = Some v -> g' f = Some v) -> rule g q = rule g' q.

(* What a run that settles with an answer does, it does again from a store
   above, or a tell of it is refused there. *)
Definition persistence :=
  forall s p v s1, run improve final rule declare s p (Gives (Ok v)) s1 -> waiting s1 = [] ->
  forall t, below s t ->
  (exists t1, run improve final rule declare t p (Gives (Ok v)) t1 /\ below s1 t1 /\ waiting t1 = []) \/
  (exists t1, run improve final rule declare t p (Gives (Refused tell_refused)) t1).

(* --------------------------------------------------------- the bridge *)

(* The one lemma the settled theorems over the design rest on: a check of
   the design is a monotone function of the store, its tells its value
   (Wakes.v's checks), and running again a check that has run changes
   nothing. It rests on `persistence`, and is open. Who rests on it:
   - rules/Settled.v's `restriction_settles`, `relaxation_settles` and
     `both_settle`, carried to Design.v;
   - Wakes.v's `every_order_ends_alike`, carried to Design.v, and with it
     that a program cannot both settle at an answer and end with a check
     kept;
   - conduct/'s blocks, whose `Locality.v` is the case where no check is
     kept. *)
Definition check_monotone :=
  forall s q us a s1, checked improve final rule declare s q us a (Gives (Ok 0)) s1 -> waiting s1 = waiting s ->
  forall t, below s t ->
  (exists t1, checked improve final rule declare t q us a (Gives (Ok 0)) t1 /\ below s1 t1) \/
  (exists d t1, checked improve final rule declare t q us a (Gives (Refused d)) t1).

Definition check_again_changes_nothing :=
  forall s q us a s1, checked improve final rule declare s q us a (Gives (Ok 0)) s1 -> waiting s1 = waiting s ->
  checked improve final rule declare s1 q us a (Gives (Ok 0)) s1.

End Later.
