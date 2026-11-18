(* Each reading is needed, over the design: a program that never makes a
   given reading cannot tell apart two stores that differ only in what
   that reading sees. A refinement reads whether a variable is known (it
   refuses where it is), so where the reading of what is known is taken
   away, both stores know something or both nothing.
   `NewCell` is not among them: the place it reads is read also by a
   frame's mark, by settling (`made_since`), by which kept check is which
   (`same_check`) and by what a conflict names, so the place is forced
   (`state_is_forced`, DForced.v) and no one reading of it is. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore DSimulate.
Import ListNotations.

Inductive look := LType | LValue | LKnown | LForce.

Definition alike_binding (x : look) (b b' : binding) : Prop :=
  (x = LType \/ type_ b = type_ b') /\ (x = LValue \/ value b = value b') /\
  (x = LKnown \/ known b = known b') /\ (known b = None <-> known b' = None).

(* An ask names the variables its question uses, so it reads their whole
   bindings for its key: a program that takes a look away asks only
   questions that name no variable. *)
Definition looks_not (x : look) (st : step) : Prop :=
  match x, st with
  | LType, SAsk (TypeAt _) | LValue, SAsk (ValueAt _) | LKnown, SAsk (KnownAt _)
  | LForce, SAsk (InForce _) => False
  | (LType | LValue | LKnown), SAsk (Ruled _ us) | (LType | LValue | LKnown), SCheck _ us => us = []
  | _, _ => True
  end.

Definition pending_alike (x : look) (c c' : pending) : Prop :=
  of_question c = of_question c' /\ told_answer c = told_answer c' /\ on c = on c' /\
  Forall2 (alike_binding x) (at_scope c) (at_scope c') /\ (x = LForce \/ at_forces c = at_forces c') /\
  at_open c = at_open c' /\ of_uses c = of_uses c' /\ looks_not x (SCheck (of_question c) (of_uses c)) /\
  at_place c = at_place c'.

Definition hidden (x : look) (s t : state) : Prop :=
  facts s = facts t /\ open s = open t /\ place s = place t /\
  (x = LForce \/ forces s = forces t) /\ Forall2 (alike_binding x) (scope s) (scope t) /\
  Forall2 (pending_alike x) (waiting s) (waiting t) /\ mark s = mark t.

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
Lemma alike_equal x l m : Forall2 (alike_binding x) l m -> x = LForce -> l = m.
Proof.
  induction 1 as [|[t v k] [t' v' k'] l m [T [V [K _]]] _ IH]; intros X; auto. rewrite (IH X).
  subst; simpl in *; destruct T as [T|T]; try discriminate; destruct V as [V|V]; try discriminate;
    destruct K as [K|K]; try discriminate; subst; auto.
Qed.

(* What reads a kept check through its fact, question and place reads
   alike checks alike. *)
Lemma Forall2_filter_by x (g : pending -> bool) l m :
  (forall c c', pending_alike x c c' -> g c = g c') -> Forall2 (pending_alike x) l m ->
  Forall2 (pending_alike x) (filter g l) (filter g m).
Proof.
  intros G. induction 1 as [|c c' l m P _ IH]; simpl; auto. rewrite (G _ _ P). destruct (g c'); auto.
Qed.

Lemma Forall2_remove x c c' l m :
  pending_alike x c c' -> Forall2 (pending_alike x) l m ->
  Forall2 (pending_alike x) (remove_one c l) (remove_one c' m).
Proof.
  intros Pc. induction 1 as [|a a' l m P F IH]; simpl; auto.
  unfold same_check. rewrite (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 P)))))))),
    (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Pc)))))))).
  destruct (same_path _ _); auto.
Qed.

Section Needed.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Lemma alike_parts x c c' : pending_alike x c c' ->
  on c = on c' /\ at_place c = at_place c' /\ item_stage declare c = item_stage declare c' /\ at_open c = at_open c'.
Proof. intros [Q [_ [O [_ [_ [Oc [_ [_ Pl]]]]]]]]. unfold item_stage. rewrite Q. auto. Qed.

Lemma still_kept_alike x s t c c' : Forall2 (pending_alike x) (waiting s) (waiting t) -> pending_alike x c c' ->
  still_kept s c = still_kept t c'.
Proof.
  intros W Pc. unfold still_kept. destruct (alike_parts _ _ _ Pc) as [O [Pl _]].
  generalize dependent (waiting t). generalize (waiting s). intros l m W.
  induction W as [|a a' l m P _ IH]; simpl; auto. destruct (alike_parts _ _ _ P) as [O' [Pl' _]].
  unfold same_check in *. rewrite O, Pl, O', Pl' in *. f_equal. exact IH.
Qed.

Lemma next_item_alike x l m : Forall2 (pending_alike x) l m ->
  match next_item declare l, next_item declare m with
  | Some c, Some c' => pending_alike x c c' | None, None => True | _, _ => False end.
Proof.
  induction 1 as [|c c' l m P _ IH]; simpl; auto. destruct (alike_parts _ _ _ P) as [O [Pl [St _]]]. rewrite O.
  destruct (on c'); [exact IH |].
  destruct (next_item declare l) as [d|], (next_item declare m) as [d'|]; try contradiction; auto.
  destruct (alike_parts _ _ _ IH) as [_ [Pd [Sd _]]]. unfold before. rewrite St, Sd, Pl, Pd.
  destruct (_ || _)%bool; auto.
Qed.

Lemma waits_outside_alike x s t l m : (forall f, made_inside s f = made_inside t f) -> Forall2 (pending_alike x) l m ->
  waits_outside s l = waits_outside t m.
Proof.
  intros Mi. induction 1 as [|c c' l m P _ IH]; simpl; auto. destruct (alike_parts _ _ _ P) as [O _]. rewrite O.
  destruct (on c'); [rewrite Mi, IH |]; auto.
Qed.

Lemma first_wait_alike x l m : Forall2 (pending_alike x) l m -> first_wait l = first_wait m.
Proof. induction 1 as [|c c' l m P _ IH]; simpl; auto. destruct (alike_parts _ _ _ P) as [O _]. rewrite O. destruct (on c'); auto. Qed.

Ltac hs := split; [|split; [|split; [|split; [|split; [|split]]]]].
Ltac hd H := let Ef := fresh "Ef" in let Eo := fresh "Eo" in let Ec := fresh "Ec" in let Ex := fresh "Ex" in
  let Es := fresh "Es" in let Ew := fresh "Ew" in let Em := fresh "Em" in destruct H as [Ef [Eo [Ec [Ex [Es [Ew Em]]]]]].

Theorem needed_look x s t p o s1 :
  (forall q, only (looks_not x) (rule q)) -> only (looks_not x) p ->
  hidden x s t -> run improve final cells_of rule declare s p o s1 -> exists t1, run improve final cells_of rule declare t p o t1.
Proof.
  intros Ru O D H.
  assert (Mi : forall a b, hidden x a b -> forall f, made_inside a f = made_inside b f)
    by (intros a b Hab f; hd Hab; unfold made_inside, maker; rewrite Eo, Em; reflexivity).
  destruct (simulate improve final cells_of rule declare (looks_not x) Ru (hidden x) (pending_alike x) eq
    (fun o => eq_refl) (fun o o' e _ => eq_sym e) (fun a b p o' e => ex_intro _ p (eq_sym e)))
    with (s := s) (p := p) (o := o) (s1 := s1) (t := t) as [o' [t1 [H1 [E1 _]]]]; subst; eauto.
  - intros a b x0 y Hab. hd Hab. rewrite Ec. reflexivity.
  - intros a b q o0 a1 Hab P e. hd Hab.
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
    + exists (with_place b (advance (place b))). simpl. unfold maker. rewrite Ec, Eo. unfold with_place; hs; simpl; auto.
  - intros a b f0 v Hab _. pose proof (Mi _ _ Hab f0) as M. hd Hab. unfold told. rewrite M.
    destruct (made_inside b f0 && holds_no_hole cells_of f0 v)%bool; auto.
    set (f := fact_code f0) in *. unfold tell_fact. rewrite Ef.
    destruct (find (facts b) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|];
      simpl; auto; hs; simpl; auto.
  - intros a b p0 Hab _. hd Hab. destruct p0; simpl.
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
    + hs; simpl; auto. destruct Ex as [?|Ex]; auto. right. congruence.
  - intros a b a1 b1 Hab Hab1. hd Hab. hd Hab1. unfold restore. hs; simpl; auto.
  - intros a b a1 b1 Hab Hab1. hd Hab. hd Hab1. unfold back. hs; simpl; auto.
  - intros a b a1 b1 Hab Hab1. hd Hab. hd Hab1. unfold with_place. hs; simpl; auto.
  - intros a b q us Hab P. hd Hab. destruct x; simpl in P; try (subst; reflexivity);
      rewrite (alike_equal _ _ _ Es) by auto; reflexivity.
  - intros a b v Hab. hd Hab. unfold viewed. hs; simpl; auto. apply Forall2_alike_refl.
  - intros a b q us v Hab _ _. hd Hab. rewrite Eo. auto.
  - intros a b k a0 Hab _. hd Hab. unfold opened. hs; simpl; auto; congruence.
  - intros a b a1 b1 Hab Hab1. hd Hab. hd Hab1. unfold closed. hs; simpl; auto; congruence.
  - intros a b q us a0 f Hab P. hd Hab. unfold keep, with_place. hs; simpl; auto; try congruence.
    constructor; auto. unfold pending_alike; simpl. repeat split; auto.
  - intros a b a1 b1 k Hab Hab1. hd Hab. hd Hab1. rewrite Ec, Eo.
    apply kept_inside_alike with (P := pending_alike x); auto.
    intros c c' Pc. destruct (alike_parts _ _ _ Pc) as [O' [_ [_ Oc]]]. auto.
  - intros a b f Hab. hd Hab. unfold woken. apply Forall2_filter_by; auto.
    intros c c' Pc. destruct (alike_parts _ _ _ Pc) as [O' _]. rewrite O'. auto.
  - intros a b Hab. hd Hab. auto.
  - intros a b c c' Hab Pc. hd Hab. apply (still_kept_alike x); auto.
  - intros a b c c' Hab P. hd Hab. pose proof P as [Q [T [On [Sc [Fo [Oc [Uc [Lc Pc]]]]]]]].
    split; [| split; [auto | split; [auto | split; [auto | exact Lc]]]].
    unfold rescope. hs; simpl; auto. apply Forall2_remove; auto.
  - intros a b c c' Hab P. hd Hab. pose proof P as [Q [T [On [Sc [Fo [Oc [Uc [Lc Pc]]]]]]]].
    unfold readied. hs; simpl; auto. constructor; [unfold pending_alike; simpl; repeat split; auto | apply Forall2_remove; auto].
  - intros a b Hab. hd Hab. unfold staged. rewrite Eo. auto.
  - intros a b Hab. hd Hab. unfold framed. hs; simpl; auto; congruence.
  - intros a b a1 b1 Hab Hab1. hd Hab. hd Hab1. unfold rejoined. hs; simpl; auto.
  - intros a b a1 b1 Hab Hab1. hd Hab. hd Hab1. unfold committed.
    replace (staged declare a) with (staged declare b) by (unfold staged; rewrite Eo; auto).
    destruct (staged declare b); [constructor |].
    rewrite Ef, Ef0. apply Forall2_filter_by; auto. intros c c' Pc. destruct (alike_parts _ _ _ Pc) as [O' _]. rewrite O'. auto.
  - intros a b Hab. pose proof (Mi _ _ Hab) as M. hd Hab. unfold blocked.
    rewrite (waits_outside_alike x a b _ _ M Ew), (first_wait_alike _ _ _ Ew).
    pose proof (next_item_alike _ _ _ Ew) as N.
    destruct (next_item declare (waiting a)), (next_item declare (waiting b)); try contradiction; auto.
  - intros a b Hab. pose proof (Mi _ _ Hab) as M. hd Hab. apply (waits_outside_alike x); auto.
  - intros a b Hab. hd Hab. apply next_item_alike. auto.
Qed.

End Needed.


(* --------------------------------------------- each writer is needed *)

Section Writers.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Definition no_tell (st : step) := match st with STell _ _ => False | _ => True end.
(* A step that takes no place: it makes no cell, asks no question, keeps
   no check and opens no frame. *)
Definition no_new_cell (st : step) :=
  match st with SAsk (NewCell _) | SAsk (Ruled _ _) | SCheck _ _ | SAttempt => False | _ => True end.

(* Without a tell no fact changes; without making a cell, asking a
   question, keeping a check or opening a frame the place does not move. *)
Theorem needed_tell :
  (forall q, only no_tell (rule q)) -> forall s p o s1,
  run improve final cells_of rule declare s p o s1 -> only no_tell p -> facts s1 = facts s.
Proof.
  intros Ru.
  apply (run_induction improve final cells_of rule declare
    (fun s p o s1 _ => only no_tell p -> facts s1 = facts s)
    (fun s p o s1 _ => only no_tell p -> facts s1 = facts s)
    (fun s o s1 _ => facts s1 = facts s)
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
  forall s p o s1, run improve final cells_of rule declare s p o s1 -> only no_new_cell p -> place s1 = place s.
Proof.
  apply (run_induction improve final cells_of rule declare
    (fun s p o s1 _ => only no_new_cell p -> place s1 = place s)
    (fun s p o s1 _ => True)
    (fun s o s1 _ => True)
    (fun s q o s1 _ => no_new_cell (SAsk q) -> place s1 = place s)
    (fun s q a o s1 _ => True)
    (fun s q us a o s1 _ => True)
    (fun s f o s1 _ => place s1 = place s)); intros; auto;
    try match goal with O : only _ _ |- _ => inversion O; subst end;
    try match goal with N : no_new_cell _ |- _ => simpl in N; try contradiction end;
    try (match goal with e : told _ _ _ _ _ = Some _ |- _ => pose proof (tell_cells _ _ _ _ (told_tell _ _ _ _ _ _ e)) end);
    try (match goal with e : enter _ _ = Some _ |- _ => destruct (enter_open _ _ _ e) as [_ [_ [? _]]] end);
    unfold restore, back, rejoined, framed, viewed, keep, rescope, with_place, undo in *; simpl in *.
  all: repeat match goal with H : only no_new_cell ?p -> _ |- _ =>
         let X := fresh in assert (X : only no_new_cell p) by auto; specialize (H X) end.
  all: repeat match goal with H : ?P -> place _ = place _, X : ?P |- _ => specialize (H X) end.
  all: try congruence.
  all: try (match goal with e : reading _ _ _ _ = Some _ |- _ => destruct q; simpl in e; inversion e; subst; simpl in *; auto; contradiction end).
  all: match goal with e : asked_now _ ?q = false, N : match ?q with _ => _ end |- _ => destruct q; simpl in e, N; try discriminate; contradiction end.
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
