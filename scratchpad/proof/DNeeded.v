(* Each reading is needed, over the design: a program that never makes a
   given reading cannot tell apart two stores that differ only in what
   that reading sees. A
   refinement reads whether a variable is known (it refuses where it is),
   so where the reading of what is known is taken away, both stores know
   something or both nothing. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore DSimulate.
Import ListNotations.

Inductive look := LType | LValue | LKnown | LForce | LCell.

Definition alike_binding (x : look) (b b' : binding) : Prop :=
  (x = LType \/ type_ b = type_ b') /\ (x = LValue \/ value b = value b') /\
  (x = LKnown \/ known b = known b') /\ (known b = None <-> known b' = None).

(* An ask names the variables its question uses, so it reads their whole
   bindings for its key: a program that takes a look away asks only
   questions that name no variable. *)
Definition looks_not (x : look) (st : step) : Prop :=
  match x, st with
  | LType, SAsk (TypeAt _) | LValue, SAsk (ValueAt _) | LKnown, SAsk (KnownAt _)
  | LForce, SAsk (InForce _) | LCell, SAsk (NewCell _) => False
  | (LType | LValue | LKnown), SAsk (Ruled _ us) | (LType | LValue | LKnown), SCheck _ us => us = []
  | _, _ => True
  end.

Definition pending_alike (x : look) (c c' : pending) : Prop :=
  of_question c = of_question c' /\ told_answer c = told_answer c' /\ on c = on c' /\
  Forall2 (alike_binding x) (at_scope c) (at_scope c') /\ (x = LForce \/ at_forces c = at_forces c') /\
  at_open c = at_open c' /\ of_uses c = of_uses c' /\ looks_not x (SCheck (of_question c) (of_uses c)) /\
  (x = LCell \/ at_place c = at_place c').

Definition hidden (x : look) (s t : state) : Prop :=
  facts s = facts t /\ open s = open t /\ (x = LCell \/ place s = place t) /\
  (x = LForce \/ forces s = forces t) /\ Forall2 (alike_binding x) (scope s) (scope t) /\
  Forall2 (pending_alike x) (waiting s) (waiting t).


Lemma Forall2_nth {A B} (F : A -> B -> Prop) l m i :
  Forall2 F l m ->
  match nth_error l i, nth_error m i with Some a, Some b => F a b | None, None => True | _, _ => False end.
Proof. intros H. revert i. induction H; intros [|i]; simpl; auto. apply IHForall2. Qed.

Lemma Forall2_set {A B} (F : A -> B -> Prop) l m i a b :
  Forall2 F l m -> F a b -> Forall2 F (set_nth l i a) (set_nth m i b).
Proof. intros H. revert i. induction H; intros [|i] f; simpl; constructor; auto. Qed.

Lemma alike_binding_refl x b : alike_binding x b b.
Proof. unfold alike_binding. tauto. Qed.

Lemma Forall2_alike_refl x l : Forall2 (alike_binding x) l l.
Proof. induction l; constructor; auto using alike_binding_refl. Qed.

(* Where the look taken away is not of the scope, alike scopes are equal. *)
Lemma alike_equal x l m : Forall2 (alike_binding x) l m -> x = LForce \/ x = LCell -> l = m.
Proof.
  induction 1 as [|[t v k] [t' v' k'] l m [T [V [K _]]] _ IH]; intros X; auto. rewrite (IH X).
  destruct X; subst; simpl in *; destruct T as [T|T]; try discriminate; destruct V as [V|V]; try discriminate;
    destruct K as [K|K]; try discriminate; subst; auto.
Qed.

Lemma Forall2_filter x f l m :
  Forall2 (pending_alike x) l m ->
  Forall2 (pending_alike x) (filter (fun c => Nat.eqb (on c) f) l) (filter (fun c => Nat.eqb (on c) f) m).
Proof.
  induction 1 as [|c c' l m P _ IH]; simpl; auto.
  pose proof P as [_ [_ [O _]]]. rewrite O. destruct (Nat.eqb (on c') f); auto.
Qed.

Lemma Forall2_remove x c c' l m :
  pending_alike x c c' -> Forall2 (pending_alike x) l m ->
  Forall2 (pending_alike x) (remove_one c l) (remove_one c' m).
Proof.
  intros [Q [T [O _]]]. induction 1 as [|a a' l m P F IH]; simpl; auto.
  pose proof P as [Q' [T' [O' _]]]. rewrite Q, T, O, Q', T', O'.
  destruct (andb _ _); auto.
Qed.

Lemma Forall2_in x c l m :
  Forall2 (pending_alike x) l m -> In c l -> exists c', In c' m /\ pending_alike x c c'.
Proof.
  induction 1 as [|a a' l m P _ IH]; simpl; [tauto |]. intros [e|i]; [subst; eauto |].
  destruct (IH i) as [c' [I' P']]. eauto.
Qed.

Section Needed.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable rule : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.
Hypothesis rule_ext : forall g g' q, (forall f, g f = g' f) -> rule g q = rule g' q.

Ltac hs := split; [|split; [|split; [|split; [|split]]]].

Theorem needed_look x s t p o s1 :
  (forall g q, only (looks_not x) (rule g q)) -> only (looks_not x) p ->
  hidden x s t -> run improve final rule declare s p o s1 -> exists t1, run improve final rule declare t p o t1.
Proof.
  intros Ru O D H.
  destruct (simulate improve final rule declare (looks_not x) Ru (hidden x) (pending_alike x))
    with (s := s) (p := p) (o := o) (s1 := s1) (t := t) as [t1 [H1 _]]; eauto.
  - intros a b q o0 a1 [Ef [Eo [Ec [Ex [Es Ew]]]]] P e.
    destruct q; simpl in e; try discriminate; inversion e; subst; clear e.
    + exists b. simpl. rewrite Ef. hs; auto.
    + exists b. simpl. rewrite Ef. hs; auto.
    + exists b. simpl. rewrite (Forall2_length Es). hs; auto.
    + exists b. simpl. unfold entry. pose proof (Forall2_nth _ _ _ level Es) as N.
      destruct (nth_error (scope a1) level) as [b0|], (nth_error (scope b) level) as [b'|]; try contradiction; [| hs; auto].
      destruct x; simpl in P; try contradiction; destruct N as [[Hx|Hx] _]; try discriminate; rewrite Hx; hs; auto.
    + exists b. simpl. unfold entry. pose proof (Forall2_nth _ _ _ level Es) as N.
      destruct (nth_error (scope a1) level) as [b0|], (nth_error (scope b) level) as [b'|]; try contradiction; [| hs; auto].
      destruct x; simpl in P; try contradiction; destruct N as [_ [[Hx|Hx] _]]; try discriminate; rewrite Hx; hs; auto.
    + exists b. simpl. unfold entry. pose proof (Forall2_nth _ _ _ level Es) as N.
      destruct (nth_error (scope a1) level) as [b0|], (nth_error (scope b) level) as [b'|]; try contradiction; [| hs; auto].
      destruct x; simpl in P; try contradiction; destruct N as [_ [_ [[Hx|Hx] _]]]; try discriminate; rewrite Hx; hs; auto.
    + exists b. destruct x; simpl in P; try contradiction; destruct Ex as [?|Ex]; try discriminate; simpl; rewrite Ex; hs; auto.
    + exists (with_place b (advance (place b))). destruct x; simpl in P; try contradiction;
        destruct Ec as [?|Ec]; try discriminate; simpl; unfold maker; rewrite Ec, Eo; unfold with_place; hs; simpl; auto.
  - intros a b f v [_ [Eo _]] _. unfold may_tell, maker. rewrite Eo. auto.
  - intros a b f0 v [Ef [Eo [Ec [Ex [Es Ew]]]]] _. set (f := fact_code f0) in *. unfold tell_fact. rewrite Ef.
    destruct (find (facts b) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|];
      simpl; auto; hs; simpl; auto.
  - intros a b p0 [Ef [Eo [Ec [Ex [Es Ew]]]]] _. destruct p0; simpl.
    + unfold with_scope; hs; simpl; auto. apply Forall2_app; auto. constructor; [apply alike_binding_refl | auto].
    + unfold with_scope; hs; simpl; auto. apply Forall2_app; auto. constructor; [apply alike_binding_refl | auto].
    + pose proof (Forall2_nth _ _ _ level Es) as N.
      destruct (nth_error (scope a) level) as [[t' d k]|], (nth_error (scope b) level) as [[t'' d' k']|];
        try contradiction; auto.
      destruct N as [N1 [N2 [N3 N4]]]. simpl in *.
      destruct k, k'; auto; try (destruct N4 as [_ N4]; specialize (N4 eq_refl); discriminate);
        try (destruct N4 as [N4 _]; specialize (N4 eq_refl); discriminate).
      unfold with_scope; hs; simpl; auto. apply Forall2_set; auto.
      unfold alike_binding; simpl. repeat split; auto; destruct N1, N2; auto.
    + hs; simpl; auto.
      destruct Ex as [?|Ex]; auto. right. congruence.
  - intros a b a1 b1 [Ef [Eo [Ec [Ex [Es Ew]]]]] [Ef' [Eo' [Ec' [Ex' [Es' Ew']]]]]. unfold restore. hs; simpl; auto.
  - intros a b a1 b1 [Ef [Eo [Ec [Ex [Es Ew]]]]] [Ef' [Eo' [Ec' [Ex' [Es' Ew']]]]]. unfold back. hs; simpl; auto.
  - intros a b a1 b1 [Ef [Eo [Ec [Ex [Es Ew]]]]] [Ef' [Eo' [Ec' [Ex' [Es' Ew']]]]]. unfold with_place. hs; simpl; auto.
  - intros a b q us [_ [_ [_ [_ [Es _]]]]] P. destruct x; simpl in P; try (subst; reflexivity);
      rewrite (alike_equal _ _ _ Es) by auto; reflexivity.
  - intros a b v [Ef [Eo [Ec [Ex [Es Ew]]]]]. unfold viewed. hs; simpl; auto. apply Forall2_alike_refl.
  - intros a b q us v [Ef [Eo _]] _ _. rewrite Eo. auto.
  - intros a b k a0 [Ef [Eo [Ec [Ex [Es Ew]]]]] _. unfold opened. hs; simpl; auto; try congruence; try (destruct Ec as [?|Ec]; [left; auto | right; rewrite Ec; reflexivity]).
  - intros a b a1 b1 [Ef [Eo [Ec [Ex [Es Ew]]]]] [Ef' [Eo' [Ec' [Ex' [Es' Ew']]]]]. unfold closed. hs; simpl; auto; try (destruct Ec as [?|Ec]; [left; auto | right; rewrite Ec; reflexivity]).
  - intros a b q0 Ar. apply rule_ext. intros f. pose proof Ar as [Ef _]. unfold sealed_facts. rewrite Ef. auto.
  - intros a b q us a0 f [Ef [Eo [Ec [Ex [Es Ew]]]]] P. unfold keep, with_place. hs; simpl; auto; try try (destruct Ec as [?|Ec]; [left; auto | right; rewrite Ec; reflexivity]).
    constructor; auto. unfold pending_alike; simpl. repeat split; auto.
  - intros a b a1 b1 k [_ [Eo _]] [_ [_ [_ [_ [_ Ew']]]]]. rewrite Eo.
    apply kept_inside_alike; auto. intros c c' [_ [_ [_ [_ [_ [Oc _]]]]]]. exact Oc.
  - intros a b f [_ [_ [_ [_ [_ Ew]]]]]. unfold woken. apply Forall2_filter. auto.
  - intros a b [_ [_ [_ [_ [_ Ew]]]]]. auto.
  - intros a b c c' [Ef [Eo [Ec [Ex [Es Ew]]]]] P. pose proof P as [Q [T [On [Sc [Fo [Oc [Uc [Lc Pc]]]]]]]].
    split; [| split; [auto | split; [auto | split; [auto | exact Lc]]]].
    unfold rescope. hs; simpl; auto; apply Forall2_remove; auto.
  - intros a b [Ef [Eo [Ec [Ex [Es Ew]]]]]. unfold set_aside. hs; simpl; auto.
  - intros a b a1 b1 [Ef [Eo [Ec [Ex [Es Ew]]]]] [Ef' [Eo' [Ec' [Ex' [Es' Ew']]]]]. unfold rejoined. hs; simpl; auto.
  - intros c c' [_ [_ [On _]]]. auto.
Qed.

End Needed.

(* --------------------------------------------- each writer is needed *)

Section Writers.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable rule : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.

Definition no_tell (st : step) := match st with STell _ _ => False | _ => True end.
(* A step that takes no place: it makes no cell and asks no question. *)
Definition no_new_cell (st : step) :=
  match st with SAsk (NewCell _) | SAsk (Ruled _ _) | SCheck _ _ => False | _ => True end.

(* Without a tell no fact changes; without making a cell or asking a
   question the place does not move. *)
Theorem needed_tell :
  (forall g q, only no_tell (rule g q)) -> forall s p o s1,
  run improve final rule declare s p o s1 -> only no_tell p -> facts s1 = facts s.
Proof.
  intros Ru.
  apply (run_ind5 improve final rule declare
    (fun s p o s1 _ => only no_tell p -> facts s1 = facts s)
    (fun s q o s1 _ => facts s1 = facts s)
    (fun s q a o s1 _ => facts s1 = facts s)
    (fun s q us a o s1 _ => facts s1 = facts s)
    (fun s f o s1 _ => facts s1 = facts s)); intros;
    try match goal with O : only _ _ |- _ => inversion O; subst end;
    try match goal with N : no_tell (STell _ _) |- _ => destruct N end;
    unfold restore, closed, opened, viewed, keep, rescope, with_place, undo in *; simpl in *.
  all: try congruence.
  all: try (match goal with e : enter _ _ = Some _ |- _ => destruct (enter_open _ _ _ e) as [_ [? _]] end; congruence).
  all: try (match goal with e : reading _ _ _ _ = Some _ |- _ => destruct q; simpl in e; inversion e; subst; auto end).
  all: try (match goal with |- context [refused ?r] => destruct (refused r); simpl end).
  all: try (match goal with H : _ = ?F |- context [skipn (length ?F - _) ?F] => rewrite H, Nat.sub_diag; auto end).
  all: try (apply H; apply Ru).
  all: try (rewrite H; [auto | apply Ru]).
  all: try congruence.
  all: repeat match goal with H : only no_tell ?p -> _ |- _ =>
         let X := fresh in assert (X : only no_tell p) by (auto; apply Ru); specialize (H X) end.
  all: try congruence.
  all: try (match goal with e : enter _ _ = Some _ |- _ => destruct (enter_open _ _ _ e) as [_ [? _]] end; congruence).
  all: try (match goal with H : facts ?a = facts ?b |- context [skipn _ (facts ?a)] => rewrite H, Nat.sub_diag; simpl; auto end).
  all: try congruence.
  all: match goal with E : facts ?x = skipn _ (facts ?y), F : facts ?y = facts ?z |- facts ?x = facts ?z =>
         rewrite E, F, Nat.sub_diag; auto end.
Qed.

Lemma tell_cells s f v s1 : tell_fact improve s f v = Some s1 -> place s1 = place s.
Proof.
  unfold tell_fact. destruct (find (facts s) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|];
    intros e; inversion e; subst; auto.
Qed.

Theorem needed_new_cell :
  forall s p o s1, run improve final rule declare s p o s1 -> only no_new_cell p -> place s1 = place s.
Proof.
  apply (run_ind5 improve final rule declare
    (fun s p o s1 _ => only no_new_cell p -> place s1 = place s)
    (fun s q o s1 _ => no_new_cell (SAsk q) -> place s1 = place s)
    (fun s q a o s1 _ => True)
    (fun s q us a o s1 _ => True)
    (fun s f o s1 _ => place s1 = place s)); intros; auto;
    try match goal with O : only _ _ |- _ => inversion O; subst end;
    try match goal with N : no_new_cell _ |- _ => simpl in N; try contradiction end;
    try (match goal with e : tell_fact _ _ _ _ = Some _ |- _ => pose proof (tell_cells _ _ _ _ e) end);
    try (match goal with e : enter _ _ = Some _ |- _ => destruct (enter_open _ _ _ e) as [_ [_ [? _]]] end);
    unfold restore, back, rejoined, set_aside, viewed, keep, rescope, with_place, undo in *; simpl in *.
  all: repeat match goal with H : only no_new_cell ?p -> _ |- _ =>
         let X := fresh in assert (X : only no_new_cell p) by auto; specialize (H X) end.
  all: repeat match goal with H : ?P -> place _ = place _, X : ?P |- _ => specialize (H X) end.
  all: try congruence.
  all: try (match goal with e : reading _ _ _ _ = Some _ |- _ => destruct q; simpl in e; inversion e; subst; simpl in *; auto; contradiction end).
Qed.

End Writers.

(* Each put is the only one that makes its edit (a put acts on the state
   only through `enter`, so these hold of every run):
   - only Bind and Define lengthen the scope;
   - of the two, only Define opens a variable with a value;
   - only Refine changes what is known of a variable already open;
   - only Context changes what is in force. *)
Lemma length_set_nth {A} (l : list A) i a : length (set_nth l i a) = length l.
Proof. revert i. induction l; intros [|i]; simpl; auto. Qed.

Lemma nth_set_other {A} (l : list A) i j a : i <> j -> nth_error (set_nth l i a) j = nth_error l j.
Proof. revert i j. induction l; intros [|i] [|j] N; simpl; auto; try lia. Qed.

Theorem each_put_is_the_one p s s0 :
  enter p s = Some s0 ->
  match p with
  | Bind t => scope s0 = scope s ++ [Binding t None None] /\ forces s0 = forces s
  | Define t v => scope s0 = scope s ++ [Binding t (Some v) None] /\ forces s0 = forces s
  | Refine l v => length (scope s0) = length (scope s) /\ forces s0 = forces s /\
                  (forall j, j <> l -> nth_error (scope s0) j = nth_error (scope s) j) /\
                  exists t d, nth_error (scope s) l = Some (Binding t d None) /\
                              nth_error (scope s0) l = Some (Binding t d (Some v))
  | Context c v => scope s0 = scope s /\ forces s0 = (c, v) :: forces s
  end.
Proof.
  destruct p; simpl; intros e.
  - inversion e; subst. simpl. auto.
  - inversion e; subst. simpl. auto.
  - destruct (nth_error (scope s) level) as [[t d [k|]]|] eqn:n; inversion e; subst. simpl.
    rewrite length_set_nth. repeat split; auto.
    + intros j N. apply nth_set_other. auto.
    + exists t, d. split; auto. clear e. revert level n. induction (scope s) as [|x l IH]; intros [|i] n; simpl in *;
        try discriminate; [inversion n; auto | apply IH; auto].
  - inversion e; subst. simpl. auto.
Qed.
