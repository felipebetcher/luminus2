(* Steps respect what is alike.

   - `alike_equiv`: `alike` is an equivalence.
   `alike_step`, that alike machines step alike, is in Respect.v, built
   on what every read and edit of the machine gives on alike machines. *)
From Stdlib Require Import List Arith Permutation.
From Proof Require Import Design Machine Invariants Independence.
Import ListNotations.

Section Alike.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable whole : nat -> option nat.
Variable cells_of : nat -> list nat.
Variable shape_of : nat -> shape.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
Hypothesis laws : join_laws improve.
Hypothesis kept : final_is_kept improve final.

Local Abbreviation enabled := (enabled improve final whole cells_of shape_of rule declare).
Local Abbreviation reached := (reached improve final whole cells_of shape_of rule declare).
Local Abbreviation alike := Independence.alike.

(* A list related to another moved along a permutation of the other. *)
Lemma forall2_perm {A B} (R : A -> B -> Prop) a b c :
  Forall2 R a b -> Permutation b c -> exists a', Permutation a a' /\ Forall2 R a' c.
Proof.
  intros H P; revert a H; induction P as [| x b c P IH | x y b | b c d P1 IH1 P2 IH2]; intros a H.
  - exists a; split; [apply Permutation_refl | assumption].
  - inversion H as [| x' x0 a0 b0 Hx Hab]; subst.
    destruct (IH a0 Hab) as [a' [Pa Fa]]. exists (x' :: a'). split; [apply perm_skip; assumption | constructor; assumption].
  - inversion H as [| y' y0 a0 b0 Hy H1]; subst. inversion H1 as [| x' x0 a1 b1 Hx Hab]; subst.
    exists (x' :: y' :: a1). split; [apply perm_swap | repeat constructor; assumption].
  - destruct (IH1 a H) as [a1 [Pa1 Fa1]]. destruct (IH2 a1 Fa1) as [a2 [Pa2 Fa2]].
    exists a2. split; [eapply Permutation_trans; eassumption | assumption].
Qed.

Lemma forall2_flip {A B} (R : A -> B -> Prop) a b : Forall2 R a b -> Forall2 (fun y x => R x y) b a.
Proof. induction 1; constructor; assumption. Qed.

Lemma forall2_impl_in {A B} (R S : A -> B -> Prop) a b :
  (forall x y, In x a -> R x y -> S x y) -> Forall2 R a b -> Forall2 S a b.
Proof.
  intros H F; induction F as [| x y a b Hxy Hab IH]; constructor.
  - apply H; [left; reflexivity | assumption].
  - apply IH; intros; apply H; [right |]; assumption.
Qed.

Lemma forall2_compose {A B C} (R : A -> B -> Prop) (S : B -> C -> Prop) a b c :
  Forall2 R a b -> Forall2 S b c -> Forall2 (fun x z => exists y, R x y /\ S y z) a c.
Proof.
  intros H; revert c; induction H as [| x y a b Hxy Hab IH]; intros c H2; inversion H2; subst; constructor; eauto.
Qed.

Lemma forall2_refl_in {A} (R : A -> A -> Prop) l : (forall x, In x l -> R x x) -> Forall2 R l l.
Proof. induction l as [| x l IH]; intro H; constructor; [apply H; left; reflexivity | apply IH; intros; apply H; right; assumption]. Qed.

Lemma up_to_refl_in {A} (R : A -> A -> Prop) l : (forall x, In x l -> R x x) -> up_to R l l.
Proof. intro Hr; exists l; split; [apply Permutation_refl | apply forall2_refl_in; assumption]. Qed.

Lemma up_to_refl {A} (R : A -> A -> Prop) l : (forall x, R x x) -> up_to R l l.
Proof. intro Hr; apply up_to_refl_in; auto. Qed.

Lemma up_to_mono {A} (R S : A -> A -> Prop) l l' :
  (forall x y, In x l -> R x y -> S x y) -> up_to R l l' -> up_to S l l'.
Proof.
  intros H [l1 [P F]]; exists l1; split; [assumption |].
  apply forall2_impl_in with R; [| assumption]. intros x y Hx; apply H. apply Permutation_in with l1; [apply Permutation_sym |]; assumption.
Qed.

Lemma up_to_flip {A} (R : A -> A -> Prop) l l' : up_to R l l' -> up_to (fun y x => R x y) l' l.
Proof.
  intros [l1 [P F]].
  destruct (forall2_perm _ l' l1 l (forall2_flip R l1 l' F) (Permutation_sym P)) as [a [Pa Fa]].
  exists a; split; assumption.
Qed.

Lemma up_to_compose {A} (R S : A -> A -> Prop) l l' l'' :
  up_to R l l' -> up_to S l' l'' -> up_to (fun x z => exists y, R x y /\ S y z) l l''.
Proof.
  intros [l1 [P1 F1]] [l2 [P2 F2]].
  destruct (forall2_perm R l1 l' l2 F1 P2) as [a [Pa Fa]].
  exists a; split; [eapply Permutation_trans; eassumption | eapply forall2_compose; eassumption].
Qed.

Lemma up_to_sym {A} (R : A -> A -> Prop) l l' : (forall x y, R x y -> R y x) -> up_to R l l' -> up_to R l' l.
Proof. intros Hs H. apply (up_to_mono (fun y x => R x y) R l' l); [auto | apply up_to_flip; assumption]. Qed.

Lemma up_to_trans {A} (R : A -> A -> Prop) l l' l'' :
  (forall x y z, R x y -> R y z -> R x z) -> up_to R l l' -> up_to R l' l'' -> up_to R l l''.
Proof.
  intros T H1 H2. apply (up_to_mono (fun x z => exists y, R x y /\ R y z) R l l''); [| eapply up_to_compose; eassumption].
  intros x z _ [y [Hxy Hyz]]; eauto.
Qed.

Ltac seven := split; [| split; [| split; [| split; [| split; [| split]]]]].
Ltac six := split; [| split; [| split; [| split; [| split]]]].

Lemma owed_alike_refl o : owed_alike o o.
Proof. unfold owed_alike. split; [reflexivity|split; apply Permutation_refl]. Qed.
Lemma owed_alike_sym o o' : owed_alike o o' -> owed_alike o' o.
Proof. intros (A & B & C). split; [auto|split; apply Permutation_sym; auto]. Qed.
Lemma owed_alike_trans o o' o'' : owed_alike o o' -> owed_alike o' o'' -> owed_alike o o''.
Proof. intros (A & B & C) (A' & B' & C'). split; [congruence|split; eapply Permutation_trans; eauto]. Qed.

Lemma layer_alike_refl l : layer_alike l l.
Proof. split; [reflexivity|apply Permutation_refl]. Qed.
Lemma layer_alike_sym l l' : layer_alike l l' -> layer_alike l' l.
Proof. intros [A B]. split; [intro f; symmetry; apply A|apply Permutation_sym; exact B]. Qed.
Lemma layer_alike_trans l l' l'' : layer_alike l l' -> layer_alike l' l'' -> layer_alike l l''.
Proof. intros [A B] [A' B']. split; [intro f; rewrite A; apply A'|eapply Permutation_trans; eauto]. Qed.

Lemma group_alike_refl h : group_alike h h.
Proof.
  unfold group_alike. repeat split; try reflexivity; try tauto.
  all: first [apply Permutation_refl | apply up_to_refl; apply owed_alike_refl].
Qed.
Lemma group_alike_sym h h' : group_alike h h' -> group_alike h' h.
Proof.
  unfold group_alike; intros (A & B & C & D & [E E'] & F & G & O).
  refine (conj (eq_sym A) (conj (eq_sym B) (conj (eq_sym C) (conj (eq_sym D) (conj (conj (eq_sym E) (eq_sym E')) (conj _ (conj _ _))))))).
  - apply layer_alike_sym; exact F.
  - intro c; symmetry; apply G.
  - apply (up_to_sym owed_alike); [apply owed_alike_sym|exact O].
Qed.
Lemma group_alike_trans h h' h'' : group_alike h h' -> group_alike h' h'' -> group_alike h h''.
Proof.
  unfold group_alike; intros (A & B & C & D & [E E2] & F & G & O) (A' & B' & C' & D' & [E' E2'] & F' & G' & O').
  refine (conj (eq_trans A A') (conj (eq_trans B B') (conj (eq_trans C C') (conj (eq_trans D D')
            (conj (conj (eq_trans E E') (eq_trans E2 E2')) (conj _ (conj _ _))))))).
  - apply (layer_alike_trans _ _ _ F F').
  - intro c. rewrite G. apply G'.
  - apply (up_to_trans owed_alike _ (owes h')); [apply owed_alike_trans|exact O|exact O'].
Qed.

(* What is set aside nests: an induction that reaches every set-aside
   inside. *)
Section SavedInduction.
Variable P : saved -> Prop.
Hypothesis step : forall ts gs ws its xs, (forall x s, In (Aside x s) xs -> P s) -> P (Saved ts gs ws its xs).
Fixpoint saved_ind' (s : saved) : P s :=
  match s with
  | Saved ts gs ws its xs =>
      step ts gs ws its xs
        ((fix go (l : list set_aside) : forall x s, In (Aside x s) l -> P s :=
            match l with
            | [] => fun x s H => match H with end
            | Aside y s0 :: rest => fun x s H =>
                match H with
                | or_introl E => match E in _ = a return P (match a with Aside _ w => w end) with eq_refl => saved_ind' s0 end
                | or_intror H' => go rest x s H'
                end
            end) xs)
  end.
End SavedInduction.

Lemma saved_alike_refl s : saved_alike s s.
Proof.
  induction s as [ts gs ws its xs IH] using saved_ind'. constructor;
    [apply up_to_refl; auto | apply up_to_refl, group_alike_refl | apply up_to_refl; auto | apply up_to_refl; auto |].
  apply up_to_refl_in. intros [x s] Hin. constructor. apply (IH x s Hin).
Qed.

Lemma saved_alike_sym s : forall s', saved_alike s s' -> saved_alike s' s.
Proof.
  induction s as [ts gs ws its xs IH] using saved_ind'. intros s' H. inversion H as [? ts' ? gs' ? ws' ? its' ? xs' H1 H2 H3 H4 H5]; subst.
  constructor; [apply up_to_sym; auto | apply up_to_sym; [apply group_alike_sym | assumption] |
                apply up_to_sym; auto | apply up_to_sym; auto |].
  assert (H5' : up_to (fun x y => aside_alike y x) xs xs').
  { apply (up_to_mono aside_alike _ xs xs'); [| assumption].
    intros [x s] y Hin Hxy. inversion Hxy; subst. constructor. eapply IH; [exact Hin | eassumption]. }
  exact (up_to_flip _ xs xs' H5').
Qed.

Lemma saved_alike_trans s : forall s' s'', saved_alike s s' -> saved_alike s' s'' -> saved_alike s s''.
Proof.
  induction s as [ts gs ws its xs IH] using saved_ind'. intros s' s'' H H'.
  inversion H as [? ts' ? gs' ? ws' ? its' ? xs' H1 H2 H3 H4 H5]; subst.
  inversion H' as [? ts'' ? gs'' ? ws'' ? its'' ? xs'' H1' H2' H3' H4' H5']; subst.
  constructor; [eapply up_to_trans; eauto; congruence | eapply up_to_trans; [apply group_alike_trans | eassumption | eassumption] |
                eapply up_to_trans; eauto; congruence | eapply up_to_trans; eauto; congruence |].
  apply (up_to_mono (fun x z => exists y, aside_alike x y /\ aside_alike y z) aside_alike xs xs'');
    [| eapply up_to_compose; eassumption].
  intros [x s] z Hin [y [Hxy Hyz]]. inversion Hxy; subst. inversion Hyz; subst.
  constructor. eapply IH; [exact Hin | eassumption | eassumption].
Qed.

Lemma aside_alike_refl x : aside_alike x x.
Proof. destruct x; constructor; apply saved_alike_refl. Qed.
Lemma aside_alike_sym x y : aside_alike x y -> aside_alike y x.
Proof. intro H; inversion H; subst; constructor; apply saved_alike_sym; assumption. Qed.
Lemma aside_alike_trans x y z : aside_alike x y -> aside_alike y z -> aside_alike x z.
Proof.
  intros H H'; inversion H; subst; inversion H'; subst; constructor; eapply saved_alike_trans; eassumption.
Qed.

Theorem alike_equiv :
  (forall m, alike m m) /\ (forall m m', alike m m' -> alike m' m) /\
  (forall m m' m'', alike m m' -> alike m' m'' -> alike m m'').
Proof.
  unfold alike, Independence.alike. split; [| split].
  - intro m. split; [apply up_to_refl; auto | split; [apply up_to_refl, group_alike_refl |
      split; [apply up_to_refl; auto | split; [apply up_to_refl; auto | split; [apply up_to_refl, aside_alike_refl | apply up_to_refl; auto]]]]].
  - intros m m' (A & B & D & E & F & G). split; [apply up_to_sym; auto | split; [apply up_to_sym; [apply group_alike_sym | assumption] |
      split; [apply up_to_sym; auto | split; [apply up_to_sym; auto | split; [apply up_to_sym; [apply aside_alike_sym | assumption] |
      apply up_to_sym; auto]]]]].
  - intros m m' m'' (A & B & D & E & F & G) (A' & B' & D' & E' & F' & G').
    split; [eapply up_to_trans; eauto; congruence | split; [eapply up_to_trans; [apply group_alike_trans | eassumption | eassumption] |
      split; [eapply up_to_trans; eauto; congruence | split; [eapply up_to_trans; eauto; congruence |
      split; [eapply up_to_trans; [apply aside_alike_trans | eassumption | eassumption] | eapply up_to_trans; eauto; congruence]]]]].
Qed.

End Alike.
