(* What the holes' store gives depends on the equations read as a set,
   and only grows with them.

   Over `../Machine.v`'s own unifier (`walk`, `resolve`, `occurs`,
   `unify`, `free_holes`), for any binder of variables and any choice of
   which of two variables is bound. A store is read as a substitution
   (`res`: a binding added at the head replaces its variable in what the
   rest resolves to), and a store or a list of equations by the
   substitutions that unify it (`models`, `sat`). This is the proof that
   any order of Martelli and Montanari's rules gives the same most
   general unifier up to renaming ("An efficient unification algorithm",
   TOPLAS 1982), read through the unifiers: two stores with the same
   unifiers give the same answer to every reading below, whichever
   variable of a class each binds.

   - `unify_correct`: a finished unification is right. A clash where the
     store and the equations have no unifier; else the store with
     bindings added at its head, whose unifiers are exactly those of the
     store and the equations.
   - `unify_order_free`, `unify_permutation`, `unify_grows`: so a clash,
     or the unifiers of the solution, depend only on the equations read
     as a set; a clash stays a clash as the store and the equations grow.
   - `entailed_adds_nothing`, `entailed_grows`, `hole_entails_grows`:
     no binding is added exactly where the store entails the equations
     (`AtLeast` of a hole); entailed stays entailed.
   - `head_grows`, `hole_head_grows`: the rigid head a hole leads to
     (`Final` of a hole) is kept as the store grows.
   - `occurs_order_free`: the occurs check reads the unifiers.
   - `named_up_to_class`, `hole_waits_up_to_class`: what a read of
     entailment waits on is the same in every order up to the classes of
     the store with the read's equation. As a set of holes it is not
     (`waits_follow_order`): which hole of a class is bound follows the
     order of the equations, and the bound one is named.
   - `fold_store_exact`, `store_of_order_free`, `store_of_grows`: the
     store of layers (`store_of`) is the same in every order where the
     layers agree. Where they disagree it passes over the later of two
     equations, and what it gives follows their order
     (`disagreeing_layers_follow_order`); the machine fails a frame,
     round or group whose equations disagree at the end of the step.
   - `agree_order_free`, `agree_permutation`, `agree_grows`: `agree`
     reads the equations of the layers and the obligations as a set; a
     disagreement stays one as they grow, while the obligations already
     there keep the holes they bind as their own (`binder_of`).

   The fuel. `unify_fuel` stays the machine's constant. A finished
   outcome does not depend on the fuel (`unify_more`), and some fuel
   always finishes (`unify_finishes`), by Martelli and Montanari's
   measure: a binding takes one variable from those the equations name
   resolved, and every other step shortens the equations resolved. The
   measure needs terms of finite size: a value's parts are smaller than
   it (`parts_smaller`), as they are where a term is made after its
   parts. The machine reads nothing cut short as an answer: `store_of`,
   `named` and `agree` give None there, and a walk that finished named
   every hole (`free_holes_sound`), at any fuel. So every theorem here
   speaks of what finished, at whatever fuel: the store `store_of` made
   (`store_of_made`), the holes `named` gave. *)
From Stdlib Require Import List Arith Bool Lia Permutation.
From Proof Require Import Design Machine.
Import ListNotations.

Transparent unify free_holes.

Lemma path_eq a b : same_path a b = true <-> a = b.
Proof.
  revert b; induction a as [|x a IH]; intros [|y b]; simpl; split; intro E; try discriminate; auto.
  - apply andb_prop in E as [E1 E2]. apply Nat.eqb_eq in E1. apply IH in E2. subst. reflexivity.
  - injection E as -> ->. rewrite Nat.eqb_refl. simpl. apply IH. reflexivity.
Qed.

Lemma runs_eq a b : same_runs a b = true <-> a = b.
Proof.
  revert b; induction a as [|[g x] a IH]; intros [|[h y] b]; simpl; split; intro E; try discriminate; auto.
  - apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2].
    apply path_eq in E1. apply Nat.eqb_eq in E2. apply IH in E3. subst. reflexivity.
  - injection E as -> -> ->. rewrite (proj2 (path_eq h h) eq_refl), Nat.eqb_refl. simpl. apply IH. reflexivity.
Qed.

Lemma var_eq a b : same_var a b = true <-> a = b.
Proof.
  destruct a as [p x], b as [q y]. unfold same_var. simpl. split; intro E.
  - apply andb_prop in E as [E1 E2]. apply runs_eq in E1. apply Nat.eqb_eq in E2. subst. reflexivity.
  - injection E as -> ->. rewrite (proj2 (runs_eq q q) eq_refl), Nat.eqb_refl. reflexivity.
Qed.

Definition var_dec (a b : var) : {a = b} + {a <> b}.
Proof.
  destruct (same_var a b) eqn:E; [left; apply var_eq; exact E | right; intro H; apply var_eq in H; congruence].
Defined.

Lemma same_var_false a b : a <> b -> same_var a b = false.
Proof. intro H. destruct (same_var a b) eqn:E; auto. apply var_eq in E. contradiction. Qed.

(* ------------------------------------------------------------ terms *)

#[warnings="-register-all"] Inductive term := TV (x : var) | TF (h : nat) (ts : list term).

Section term_rect.
Variable P : term -> Prop.
Hypothesis on_var : forall x, P (TV x).
Hypothesis on_head : forall h ts, Forall P ts -> P (TF h ts).
Fixpoint term_rect' (t : term) : P t :=
  match t with
  | TV x => on_var x
  | TF h ts => on_head h ts ((fix go (l : list term) : Forall P l :=
                               match l with [] => Forall_nil _ | u :: l => Forall_cons _ (term_rect' u) (go l) end) ts)
  end.
End term_rect.

Fixpoint tsize (t : term) : nat := match t with TV _ => 1 | TF _ ts => S (list_sum (map tsize ts)) end.
Fixpoint subst (th : var -> term) (t : term) : term := match t with TV x => th x | TF h ts => TF h (map (subst th) ts) end.
Fixpoint vars (t : term) : list var := match t with TV x => [x] | TF _ ts => flat_map vars ts end.

Lemma tsize_pos t : 1 <= tsize t.
Proof. destruct t; simpl; lia. Qed.

Lemma subst_ext f g t : (forall x, In x (vars t) -> f x = g x) -> subst f t = subst g t.
Proof.
  induction t as [x|h ts IH] using term_rect'; simpl; intro E.
  - apply E. left. reflexivity.
  - f_equal. induction IH as [|u ts Hu IH' IHts]; simpl; auto.
    simpl in E. f_equal.
    + apply Hu. intros x Hx. apply E. apply in_or_app. left. exact Hx.
    + apply IHts. intros x Hx. apply E. apply in_or_app. right. exact Hx.
Qed.

Lemma subst_subst f g t : subst f (subst g t) = subst (fun x => subst f (g x)) t.
Proof.
  induction t as [x|h ts IH] using term_rect'; simpl; auto.
  f_equal. rewrite map_map. apply map_ext_in. intros u Hu. rewrite Forall_forall in IH. apply IH. exact Hu.
Qed.

Lemma subst_var t : subst TV t = t.
Proof.
  induction t as [x|h ts IH] using term_rect'; simpl; auto.
  f_equal. rewrite <- (map_id ts) at 2. apply map_ext_in. intros u Hu. rewrite Forall_forall in IH. apply IH. exact Hu.
Qed.

Lemma vars_subst f t y : In y (vars (subst f t)) <-> exists x, In x (vars t) /\ In y (vars (f x)).
Proof.
  induction t as [x|h ts IH] using term_rect'; simpl.
  - split; [intro H; exists x; auto | intros [z [Hz H]]; destruct Hz as [<-|[]]; exact H].
  - rewrite flat_map_concat_map, map_map, <- flat_map_concat_map. rewrite !in_flat_map. split.
    + intros [u [Hu Hy]]. rewrite Forall_forall in IH. apply (IH u Hu) in Hy as [x [Hx Hy]].
      exists x. split; auto. apply in_flat_map. exists u. auto.
    + intros [x [Hx Hy]]. apply in_flat_map in Hx as [u [Hu Hx]]. exists u. split; auto.
      rewrite Forall_forall in IH. apply (IH u Hu). exists x. auto.
Qed.

Lemma list_sum_in a l : In a l -> a <= list_sum l.
Proof. induction l as [|b l IH]; simpl; [intros []|intros [->|H]; [lia | specialize (IH H); lia]]. Qed.

Lemma size_in f t x : In x (vars t) -> tsize (f x) <= tsize (subst f t).
Proof.
  induction t as [y|h ts IH] using term_rect'; simpl.
  - intros [<-|[]]. lia.
  - intro H. apply in_flat_map in H as [u [Hu Hx]]. rewrite Forall_forall in IH.
    specialize (IH u Hu Hx). rewrite map_map.
    assert (tsize (subst f u) <= list_sum (map (fun x0 => tsize (subst f x0)) ts)).
    { apply list_sum_in. apply in_map_iff. exists u. auto. }
    lia.
Qed.

Lemma size_strict f t x : In x (vars t) -> t <> TV x -> tsize (f x) < tsize (subst f t).
Proof.
  destruct t as [y|h ts]; simpl.
  - intros [<-|[]] N. contradiction.
  - intros H _. apply in_flat_map in H as [u [Hu Hx]].
    pose proof (size_in f u x Hx). rewrite map_map.
    assert (tsize (subst f u) <= list_sum (map (fun x0 => tsize (subst f x0)) ts)).
    { apply list_sum_in. apply in_map_iff. exists u. auto. }
    lia.
Qed.

(* A variable never equals a term that holds it and is not it. *)
Lemma no_cycle f t x : In x (vars t) -> t <> TV x -> f x <> subst f t.
Proof. intros H N E. pose proof (size_strict f t x H N). rewrite <- E in H0. lia. Qed.

Lemma map_eq_combine {A B} (f : A -> term) (g : B -> term) xs ys :
  length xs = length ys ->
  (map f xs = map g ys <-> Forall (fun p => f (fst p) = g (snd p)) (combine xs ys)).
Proof.
  revert ys; induction xs as [|a xs IH]; intros [|b ys] L; simpl in *; try discriminate.
  - split; auto.
  - injection L as L. split.
    + intro E. injection E as E1 E2. constructor; auto. apply IH; auto.
    + intro F. inversion F; subst. f_equal; auto. apply IH; auto.
Qed.

Lemma flat_map_map {A B C} (f : B -> list C) (g : A -> B) l : flat_map f (map g l) = flat_map (fun a => f (g a)) l.
Proof. induction l; simpl; congruence. Qed.

Lemma find_var_in s z b : find_var s z = Some b -> In (z, b) s.
Proof.
  induction s as [|[x c] s IH]; simpl; [discriminate|].
  destruct (same_var x z) eqn:E; intro H.
  - injection H as <-. apply var_eq in E. subst. left. reflexivity.
  - right. auto.
Qed.


(* ------------------------------------------------------------ classes *)

(* Two stores with the same unifiers, before ([nu1], [nu2]) and after
   ([mu1], [mu2]) some equations: what each binds anew, and the variables
   of what those resolve to, meet class by class. *)
Section Classes.
Variables mu1 mu2 nu1 nu2 : var -> term.
Hypothesis F1 : forall z, subst mu1 (mu2 z) = mu1 z.
Hypothesis F2 : forall z, subst mu2 (mu1 z) = mu2 z.
Hypothesis G1 : forall z, subst nu1 (nu2 z) = nu1 z.
Hypothesis H2 : forall z, subst mu2 (nu2 z) = mu2 z.
Hypothesis I1 : forall z w, In w (vars (mu1 z)) -> mu1 w = TV w /\ nu1 w = TV w.
Hypothesis I2 : forall z w, In w (vars (mu2 z)) -> mu2 w = TV w.
Hypothesis J2 : forall z w, In w (vars (nu2 z)) -> nu2 w = TV w.

Definition moved (nu mu : var -> term) x := nu x = TV x /\ mu x <> TV x.
Definition touched (nu mu : var -> term) w := moved nu mu w \/ exists v, moved nu mu v /\ In w (vars (mu v)).

Lemma var_image (A B : var -> term) z q : subst A (B z) = TV q -> exists r, B z = TV r /\ A r = TV q.
Proof. destruct (B z) as [r|h ts]; simpl; [eauto|discriminate]. Qed.

Lemma is_var_dec (t : term) (r : var) : {t = TV r} + {t <> TV r}.
Proof. destruct t as [q|h ts]; [destruct (var_dec q r); [left; congruence|right; congruence]|right; discriminate]. Qed.

Lemma moved_class w : moved nu1 mu1 w -> exists y, touched nu2 mu2 y /\ mu2 w = mu2 y.
Proof.
  intros [Nw Mw].
  pose proof (G1 w) as Gw. rewrite Nw in Gw. destruct (var_image nu1 nu2 w w Gw) as [r [Er Nr]].
  assert (Rr : nu2 r = TV r) by (apply (J2 w r); rewrite Er; left; auto).
  assert (Hw : mu2 w = mu2 r) by (rewrite <- H2, Er; reflexivity).
  destruct (is_var_dec (mu2 r) r) as [Mr|Mr]; [|exists r; split; [left; split; auto|auto]].
  rewrite Mr in Hw. pose proof (F2 w) as Q. rewrite Hw in Q.
  destruct (var_image mu2 mu1 w r Q) as [u [Eu Mu]].
  assert (Du : u <> w) by (intros ->; contradiction).
  destruct (I1 w u ltac:(rewrite Eu; left; auto)) as [Mu1 Nu1].
  destruct (is_var_dec (nu2 u) u) as [N2u|N2u].
  - destruct (var_dec u r) as [->|Dur].
    + rewrite Nu1 in Nr. injection Nr as ->. contradiction.
    + exists u. split; [left; split; auto; rewrite Mu; congruence|]. rewrite Hw, Mu. reflexivity.
  - pose proof (G1 u) as Gu. rewrite Nu1 in Gu. destruct (var_image nu1 nu2 u u Gu) as [q [Eq Nq]].
    assert (Rq : nu2 q = TV q) by (apply (J2 u q); rewrite Eq; left; auto).
    assert (Mq : mu2 q = TV r) by (rewrite <- Mu, <- (H2 u), Eq; reflexivity).
    destruct (var_dec q r) as [->|Dqr].
    + rewrite Nr in Nq. injection Nq as ->. contradiction.
    + exists q. split; [left; split; auto; rewrite Mq; congruence|]. rewrite Hw, Mq. reflexivity.
Qed.

Lemma touched_class w : touched nu1 mu1 w -> exists y, touched nu2 mu2 y /\ mu2 w = mu2 y.
Proof.
  intros [Mv|[v [Mv Hw]]]; [apply moved_class; auto|].
  destruct Mv as [Nv Mv'].
  destruct (I1 v w Hw) as [M1w N1w].
  pose proof (F1 w) as Q. rewrite M1w in Q. destruct (var_image mu1 mu2 w w Q) as [w' [E2w M1w']].
  assert (R2w' : mu2 w' = TV w') by (apply (I2 w w'); rewrite E2w; left; auto).
  assert (Inw' : In w' (vars (mu2 v))) by (rewrite <- F2; apply vars_subst; exists w; rewrite E2w; split; [exact Hw|left; auto]).
  destruct (is_var_dec (nu2 v) v) as [N2v|N2v].
  - destruct (is_var_dec (mu2 v) v) as [M2v|M2v].
    + rewrite M2v in Inw'. destruct Inw' as [<-|[]].
      destruct (moved_class v (conj Nv Mv')) as [y [Ty Ey]]. exists y. split; auto. rewrite E2w, <- M2v. exact Ey.
    + exists w'. split; [right; exists v; split; [split; auto|auto]|]. rewrite E2w, R2w'. reflexivity.
  - pose proof (G1 v) as Gv. rewrite Nv in Gv. destruct (var_image nu1 nu2 v v Gv) as [r [Er Nr]].
    assert (Rr : nu2 r = TV r) by (apply (J2 v r); rewrite Er; left; auto).
    assert (Hv : mu2 v = mu2 r) by (rewrite <- H2, Er; reflexivity).
    destruct (is_var_dec (mu2 r) r) as [M2r|M2r].
    + rewrite Hv, M2r in Inw'. destruct Inw' as [<-|[]].
      destruct (moved_class v (conj Nv Mv')) as [y [Ty Ey]]. exists y. split; auto. rewrite E2w, <- M2r, <- Hv. exact Ey.
    + exists w'. split; [right; exists r; split; [split; auto|rewrite <- Hv; exact Inw']|]. rewrite E2w, R2w'. reflexivity.
Qed.
End Classes.

(* ------------------------------------------------------------ the store read as substitutions *)

Section Store.
Variable shape_of : nat -> shape.
(* Terms of finite size: a value's parts are smaller than it. *)
Variable size : nat -> nat.
Hypothesis parts_smaller : forall v h a x, shape_of v = Rigid h a -> In x a -> size x < size v.
Variable binder : runs -> nat -> runs.

Local Abbreviation walk := (walk shape_of binder).
Local Abbreviation resolve := (resolve shape_of binder).
Local Abbreviation occurs := (occurs shape_of binder).
Local Abbreviation unify := (unify shape_of binder).
Local Abbreviation free_holes := (free_holes shape_of binder).

Fixpoint den_in (fuel : nat) (ctx : runs) (v : nat) : term :=
  match fuel with
  | 0 => TF 0 []
  | S n => match shape_of v with Refers c => TV (binder ctx c, c) | Rigid h a => TF h (map (den_in n ctx) a) end
  end.
(* What a value read in [ctx] denotes. *)
Definition den ctx v := den_in (S (size v)) ctx v.

Lemma den_in_enough n m ctx v : size v < n -> size v < m -> den_in n ctx v = den_in m ctx v.
Proof.
  revert m v; induction n as [|n IH]; intros [|m] v Hn Hm; try lia. simpl.
  destruct (shape_of v) as [c|h a] eqn:S; auto. f_equal. apply map_ext_in. intros x Hx.
  pose proof (parts_smaller v h a x S Hx). apply IH; lia.
Qed.

Lemma den_rigid ctx v h a : shape_of v = Rigid h a -> den ctx v = TF h (map (den ctx) a).
Proof.
  intro S. unfold den at 1. simpl. rewrite S. f_equal. apply map_ext_in. intros x Hx.
  pose proof (parts_smaller v h a x S Hx). unfold den. apply den_in_enough; lia.
Qed.

Lemma den_refers ctx v c : shape_of v = Refers c -> den ctx v = TV (binder ctx c, c).
Proof. intro S. unfold den. simpl. rewrite S. reflexivity. Qed.

Definition dside (x : side) : term := match x with Of_hole c => TV c | Of_value ctx v => den ctx v end.
Definition dbound (b : bound) : term := dside (side_of b).

Definition one (x : var) (u : term) : var -> term := fun z => if var_dec z x then u else TV z.

(* What a store resolves each variable to: a binding added at the head
   replaces its variable in what the rest resolves to. *)
Fixpoint res (s : list (var * bound)) : var -> term :=
  match s with
  | [] => TV
  | (x, b) :: s' => fun y => subst (one x (subst (res s') (dbound b))) (res s' y)
  end.
Definition rs s t := subst (res s) t.

(* A store as unification builds it: each binding of a variable unbound
   before it, to a variable unbound before it or to a value with a rigid
   head that, resolved, does not hold the variable. *)
Inductive wf : list (var * bound) -> Prop :=
| wf_nil : wf []
| wf_hole s x y : wf s -> find_var s x = None -> find_var s y = None -> x <> y -> wf ((x, To_hole y) :: s)
| wf_value s x ctx v h a : wf s -> find_var s x = None -> shape_of v = Rigid h a ->
    ~ In x (vars (rs s (den ctx v))) -> wf ((x, To_value ctx v) :: s).

Definition models (th : var -> term) (s : list (var * bound)) : Prop :=
  Forall (fun e => th (fst e) = subst th (dbound (snd e))) s.
Definition sat (th : var -> term) (eqs : list (side * side)) : Prop :=
  Forall (fun e => subst th (dside (fst e)) = subst th (dside (snd e))) eqs.

Lemma rs_cons s x b t : rs ((x, b) :: s) t = subst (one x (rs s (dbound b))) (rs s t).
Proof. unfold rs. rewrite subst_subst. reflexivity. Qed.

Lemma res_unbound s z : wf s -> find_var s z = None -> res s z = TV z.
Proof.
  intro W; induction W as [|s x y W IH|s x ctx v h a W IH]; intro F; simpl in *; auto;
    destruct (same_var x z) eqn:E; try discriminate; rewrite IH by exact F; simpl; unfold one;
    destruct (var_dec z x); auto; subst; rewrite (proj2 (var_eq x x) eq_refl) in E; discriminate.
Qed.

Lemma wf_inv s x b : wf ((x, b) :: s) ->
  wf s /\ find_var s x = None /\ ~ In x (vars (rs s (dbound b))) /\ rs s (dbound b) <> TV x /\
  match b with To_hole y => find_var s y = None | To_value _ v => exists h a, shape_of v = Rigid h a end.
Proof.
  intro W. inversion W as [|s' x' y W' F Fy N|s' x' ctx v h a W' F S N]; subst.
  - unfold dbound, rs. simpl. rewrite (res_unbound s y W' Fy). simpl.
    repeat split; auto; [intros [E|[]]; auto | congruence].
  - unfold dbound. simpl. repeat split; auto; [|eauto].
    unfold rs. rewrite (den_rigid ctx v h a S). simpl. discriminate.
Qed.

Lemma vars_res_unbound s y w : wf s -> In w (vars (res s y)) -> find_var s w = None.
Proof.
  intro W; revert y w; induction W as [|s x y0 W IH F Fy N|s x ctx v h a W IH F S N]; intros y w.
  - simpl. intros [<-|[]]. reflexivity.
  - assert (WW : wf ((x, To_hole y0) :: s)) by (constructor; auto).
    destruct (wf_inv _ _ _ WW) as [_ [_ [Nx _]]].
    simpl. intro H. apply vars_subst in H as [z [Hz Hw]]. pose proof (IH _ _ Hz) as Fz.
    unfold one in Hw. destruct (var_dec z x) as [->|D].
    + assert (find_var s w = None).
      { first [exact (IH _ _ Hw) | (apply vars_subst in Hw as [z' [_ Hw']]; exact (IH _ _ Hw'))]. }
      destruct (same_var x w) eqn:E; auto. apply var_eq in E. subst. contradiction.
    + destruct Hw as [<-|[]]. destruct (same_var x z) eqn:E; auto. apply var_eq in E. subst. contradiction.
  - assert (WW : wf ((x, To_value ctx v) :: s)) by (econstructor; eauto).
    destruct (wf_inv _ _ _ WW) as [_ [_ [Nx _]]].
    simpl. intro H. apply vars_subst in H as [z [Hz Hw]]. pose proof (IH _ _ Hz) as Fz.
    unfold one in Hw. destruct (var_dec z x) as [->|D].
    + assert (find_var s w = None).
      { first [exact (IH _ _ Hw) | (apply vars_subst in Hw as [z' [_ Hw']]; exact (IH _ _ Hw'))]. }
      destruct (same_var x w) eqn:E; auto. apply var_eq in E. subst. contradiction.
    + destruct Hw as [<-|[]]. destruct (same_var x z) eqn:E; auto. apply var_eq in E. subst. contradiction.
Qed.

Lemma vars_rs_unbound s t w : wf s -> In w (vars (rs s t)) -> find_var s w = None.
Proof. intros W H. unfold rs in H. apply vars_subst in H as [z [_ H]]. exact (vars_res_unbound s z w W H). Qed.

Lemma subst_one_out x u t : ~ In x (vars t) -> subst (one x u) t = t.
Proof.
  intro N. rewrite <- (subst_var t) at 2. apply subst_ext. intros z Hz. unfold one.
  destruct (var_dec z x); auto. subst. contradiction.
Qed.

Lemma res_cons_eq s x b y : res ((x, b) :: s) y = subst (one x (rs s (dbound b))) (res s y).
Proof. reflexivity. Qed.

Lemma res_head s x b : wf s -> find_var s x = None -> ~ In x (vars (rs s (dbound b))) ->
  res ((x, b) :: s) x = rs ((x, b) :: s) (dbound b).
Proof.
  intros W F N. rewrite rs_cons, (subst_one_out _ _ _ N), res_cons_eq, (res_unbound s x W F).
  simpl. unfold one. destruct (var_dec x x); congruence.
Qed.

(* The store's resolution is a unifier of it. *)
Lemma res_models s : wf s -> models (res s) s.
Proof.
  induction s as [|[x b] s IH]; intro W; [constructor|].
  destruct (wf_inv _ _ _ W) as [Ws [F [N _]]]. constructor.
  - cbn [fst snd]. apply res_head; auto.
  - specialize (IH Ws). unfold models in *. rewrite Forall_forall in *. intros [x' b'] Hin. specialize (IH _ Hin).
    cbn [fst snd] in *. rewrite res_cons_eq, IH, subst_subst. apply subst_ext. intros. rewrite res_cons_eq. reflexivity.
Qed.

(* Every unifier of the store factors through its resolution. *)
Lemma models_res s th : wf s -> models th s -> forall y, subst th (res s y) = th y.
Proof.
  induction s as [|[x b] s IH]; intros W M y; [reflexivity|].
  destruct (wf_inv _ _ _ W) as [Ws _].
  inversion M as [|e l Hx Ms]; subst. cbn [fst snd] in Hx. specialize (IH Ws Ms).
  rewrite res_cons_eq, subst_subst. transitivity (subst th (res s y)); [|apply IH]. apply subst_ext. intros z _. unfold one.
  destruct (var_dec z x) as [->|]; auto. rewrite Hx. unfold rs. rewrite subst_subst.
  apply subst_ext. intros; apply IH.
Qed.

Lemma models_rs s th t : wf s -> models th s -> subst th (rs s t) = subst th t.
Proof. intros W M. unfold rs. rewrite subst_subst. apply subst_ext. intros; apply models_res; auto. Qed.

Lemma res_idem s y : wf s -> subst (res s) (res s y) = res s y.
Proof. intro W. apply models_res; auto. apply res_models; auto. Qed.

Lemma res_bound s z : wf s -> find_var s z <> None -> res s z <> TV z.
Proof.
  induction s as [|[x b] s IH]; intros W B; [simpl in B; congruence|].
  destruct (wf_inv _ _ _ W) as [Ws [F [N [U Hb]]]].
  rewrite res_cons_eq. simpl in B. destruct (same_var x z) eqn:E.
  - apply var_eq in E. subst. rewrite (res_unbound s z Ws F). simpl. unfold one. destruct (var_dec z z); congruence.
  - specialize (IH Ws B). destruct (res s z) eqn:R; simpl; [|discriminate].
    unfold one. destruct (var_dec x0 x) as [->|D]; [|congruence].
    intro Q. assert (Hz : In z (vars (rs s (dbound b)))) by (rewrite Q; left; auto).
    apply (vars_rs_unbound s _ z Ws) in Hz. contradiction.
Qed.

(* ------------------------------------------------------------ walking the store *)

Fixpoint pos (s : list (var * bound)) (w : var) : nat :=
  match s with [] => 0 | (x, _) :: s' => if same_var x w then length s else pos s' w end.

Lemma pos_le s w : pos s w <= length s.
Proof. induction s as [|[x b] s IH]; simpl; auto. destruct (same_var x w); lia. Qed.

Lemma pos_none s w : find_var s w = None -> pos s w = 0.
Proof. induction s as [|[x b] s IH]; simpl; auto. destruct (same_var x w); [discriminate|auto]. Qed.

Lemma pos_pos s w : find_var s w <> None -> 1 <= pos s w.
Proof. induction s as [|[x b] s IH]; simpl; [congruence|]. destruct (same_var x w); auto; lia. Qed.

(* A link leads to a variable bound later, or unbound: so no walk is
   longer than the store. *)
Lemma link_later s z y : wf s -> find_var s z = Some (To_hole y) -> find_var s y = None \/ pos s z < pos s y.
Proof.
  intro W; induction W as [|s x y0 W IH F Fy N|s x ctx v h a W IH F S N]; simpl; [discriminate| |].
  - destruct (same_var x z) eqn:E; intro H.
    + injection H as <-. left. rewrite same_var_false by congruence. exact Fy.
    + specialize (IH H). destruct (same_var x y) eqn:Ey.
      * right. pose proof (pos_le s z). simpl. lia.
      * exact IH.
  - destruct (same_var x z) eqn:E; intro H; [discriminate|].
    specialize (IH H). destruct (same_var x y) eqn:Ey.
    + right. pose proof (pos_le s z). simpl. lia.
    + exact IH.
Qed.

Lemma value_rigid s z ctx w : wf s -> find_var s z = Some (To_value ctx w) -> exists h a, shape_of w = Rigid h a.
Proof.
  intro W; induction W as [|s x y0 W IH F Fy N|s x ctx' v h a W IH F S N]; simpl; [discriminate| |].
  - destruct (same_var x z); [discriminate|]. exact IH.
  - destruct (same_var x z); [|exact IH]. intro H. injection H as <- <-. eauto.
Qed.

Definition lead_ok s (t : term) (l : lead) : Prop :=
  match l with
  | At_hole c => find_var s c = None /\ t = TV c
  | At_term ctx v h a => shape_of v = Rigid h a /\ t = rs s (den ctx v)
  end.

Lemma walk_spec s : wf s -> forall fuel z,
  (find_var s z = None /\ 1 <= fuel) \/ (length s + 2 <= fuel + pos s z /\ find_var s z <> None) ->
  lead_ok s (res s z) (walk fuel s z).
Proof.
  intros W fuel. induction fuel as [|n IH]; intros z P.
  - destruct P as [[_ P]|[P B]]; [lia|]. pose proof (pos_le s z). lia.
  - simpl. destruct (find_var s z) as [b|] eqn:F.
    + destruct P as [[P _]|[P _]]; [discriminate|].
      pose proof (res_models s W) as M. unfold models in M. rewrite Forall_forall in M.
      specialize (M _ (find_var_in s z b F)). simpl in M.
      destruct b as [ctx w|y].
      * destruct (value_rigid s z ctx w W F) as [h [a S]]. rewrite S. simpl. split; auto.
      * rewrite M. unfold dbound. simpl. apply IH.
        destruct (link_later s z y W F) as [Fy|L].
        -- left. split; auto. pose proof (pos_le s z). lia.
        -- right. split; [lia|]. intro Fy. rewrite (pos_none s y Fy) in L. lia.
    + simpl. split; auto. apply res_unbound; auto.
Qed.

Lemma walk_enough s fuel z : wf s -> S (length s) <= fuel -> lead_ok s (res s z) (walk fuel s z).
Proof.
  intros W L. apply walk_spec; auto. destruct (find_var s z) eqn:F.
  - right. split; [|congruence]. pose proof (pos_pos s z) as P. rewrite F in P. specialize (P ltac:(congruence)). lia.
  - left. split; auto. lia.
Qed.

Lemma resolve_spec s x : wf s -> lead_ok s (rs s (dside x)) (resolve s x).
Proof.
  intro W. destruct x as [c|ctx v]; unfold resolve; cbn [dside].
  - change (rs s (TV c)) with (res s c). apply walk_enough; auto.
  - destruct (shape_of v) as [c|h a] eqn:S.
    + rewrite (den_refers ctx v c S). change (rs s (TV (binder ctx c, c))) with (res s (binder ctx c, c)). apply walk_enough; auto.
    + simpl. auto.
Qed.

Lemma rs_rigid s ctx v h a : shape_of v = Rigid h a -> rs s (den ctx v) = TF h (map (fun e => rs s (den ctx e)) a).
Proof. intro S. rewrite (den_rigid ctx v h a S). unfold rs. simpl. rewrite map_map. reflexivity. Qed.

(* ------------------------------------------------------------ the occurs check and the free holes *)

Lemma occurs_sound s : wf s -> forall fuel x y b, occurs fuel s x y = Some b -> (b = true <-> In x (vars (rs s (dside y)))).
Proof.
  intros W fuel. induction fuel as [|n IH]; intros x y b E; simpl in E; [discriminate|].
  pose proof (resolve_spec s y W) as R.
  destruct (resolve s y) as [c|ctx v h args]; simpl in R.
  - destruct R as [_ R]. rewrite R. injection E as <-. simpl. rewrite var_eq. split; [intros ->; auto|intros [<-|[]]; auto].
  - destruct R as [S R]. rewrite R, (rs_rigid s ctx v h args S). simpl. rewrite flat_map_map. clear R S.
    revert b E. induction args as [|a args IHa]; intros b E; simpl in E.
    + injection E as <-. simpl. split; [discriminate|intros []].
    + simpl. rewrite in_app_iff.
      destruct (fold_right _ (Some false) args) as [[|]|] eqn:A.
      * injection E as <-. split; auto. intros _. right. apply (IHa true); auto.
      * pose proof (IHa false eq_refl) as Q. pose proof (IH x (Of_value ctx a) b E) as P. simpl in P.
        split; [intro T; left; apply P; exact T|]. intros [H|H]; [apply P; exact H|]. apply Q in H. discriminate.
      * destruct (occurs n s x (Of_value ctx a)) as [[|]|] eqn:O; try discriminate. injection E as <-.
        split; auto. intros _. left. apply (IH x (Of_value ctx a) true O). reflexivity.
Qed.

Lemma occurs_finishes s : wf s -> forall fuel x y, tsize (rs s (dside y)) < fuel -> occurs fuel s x y <> None.
Proof.
  intros W fuel. induction fuel as [|n IH]; intros x y L; [lia|]. simpl.
  pose proof (resolve_spec s y W) as R.
  destruct (resolve s y) as [c|ctx v h args]; simpl in R; [discriminate|].
  destruct R as [S R]. rewrite R, (rs_rigid s ctx v h args S) in L. simpl in L. rewrite map_map in L.
  assert (Each : forall a, In a args -> occurs n s x (Of_value ctx a) <> None).
  { intros a Ha. apply IH. simpl.
    assert (tsize (rs s (den ctx a)) <= list_sum (map (fun e => tsize (rs s (den ctx e))) args)).
    { apply list_sum_in. apply in_map_iff. eauto. }
    lia. }
  clear L R S. induction args as [|a args IHa]; simpl; [discriminate|].
  destruct (fold_right _ (Some false) args) as [[|]|] eqn:A.
  - discriminate.
  - apply Each. left. reflexivity.
  - exfalso. apply IHa; auto. intros; apply Each; right; auto.
Qed.

Lemma free_holes_spec s : wf s -> forall fuel y, tsize (rs s (dside y)) < fuel -> free_holes fuel s y = Some (vars (rs s (dside y))).
Proof.
  intros W fuel. induction fuel as [|n IH]; intros y L; [lia|]. simpl.
  pose proof (resolve_spec s y W) as R.
  destruct (resolve s y) as [c|ctx v h args]; simpl in R.
  - destruct R as [_ R]. rewrite R. reflexivity.
  - destruct R as [S R]. rewrite R, (rs_rigid s ctx v h args S) in *. simpl in *. rewrite flat_map_map.
    rewrite map_map in L.
    assert (Each : forall a, In a args -> free_holes n s (Of_value ctx a) = Some (vars (rs s (den ctx a)))).
    { intros a Ha. apply IH. simpl.
      assert (tsize (rs s (den ctx a)) <= list_sum (map (fun e => tsize (rs s (den ctx e))) args)).
      { apply list_sum_in. apply in_map_iff. eauto. }
      lia. }
    clear L R S. induction args as [|a args IHa]; simpl; auto. rewrite Each by (left; auto).
    rewrite IHa by (intros; apply Each; right; auto). reflexivity.
Qed.

(* A walk that finished reached every hole: what it gives is the holes
   of the term, at any fuel. *)
Lemma free_holes_sound s : wf s -> forall fuel y l, free_holes fuel s y = Some l -> l = vars (rs s (dside y)).
Proof.
  intros W fuel. induction fuel as [|n IH]; intros y l F; [discriminate|]. simpl in F.
  pose proof (resolve_spec s y W) as R.
  destruct (resolve s y) as [c|ctx v h args]; simpl in R.
  - destruct R as [_ R]. rewrite R. injection F as <-. reflexivity.
  - destruct R as [S R]. rewrite R, (rs_rigid s ctx v h args S). simpl. rewrite flat_map_map.
    clear R S. revert l F. induction args as [|a args IHa]; intros l F; simpl in F.
    + injection F as <-. reflexivity.
    + destruct (free_holes n s (Of_value ctx a)) as [la|] eqn:Fa; [|discriminate].
      destruct (all_of (map (fun a => free_holes n s (Of_value ctx a)) args)) as [lr|] eqn:Fr; [|discriminate].
      injection F as <-. simpl. rewrite (IH _ _ Fa). f_equal. apply IHa. reflexivity.
Qed.

(* ------------------------------------------------------------ what unification gives *)

(* A finished unification is right: a clash where the store and the
   equations have no unifier, else the store with bindings added at its
   head whose unifiers are exactly those of the store and the equations. *)
Definition unify_ok s eqs (r : unified) : Prop :=
  match r with
  | Solved s' => wf s' /\ (exists d, s' = d ++ s) /\ forall th, models th s' <-> models th s /\ sat th eqs
  | Clashes => forall th, models th s -> ~ sat th eqs
  | Spent => True
  end.

Lemma unify_ok_equiv s e1 e2 r : (forall th, models th s -> (sat th e1 <-> sat th e2)) -> unify_ok s e1 r -> unify_ok s e2 r.
Proof.
  intros E. destruct r as [s'| |]; simpl; auto.
  - intros [W [D M]]. split; [|split]; auto. intro th. rewrite M. split; intros [Ms Q]; split; auto; apply E; auto.
  - intros C th Ms Q. apply (C th Ms). apply E; auto.
Qed.

Lemma sat_cons th a b rest : sat th ((a, b) :: rest) <-> subst th (dside a) = subst th (dside b) /\ sat th rest.
Proof. unfold sat. rewrite Forall_cons_iff. reflexivity. Qed.

Lemma sat_app th e1 e2 : sat th (e1 ++ e2) <-> sat th e1 /\ sat th e2.
Proof. unfold sat. apply Forall_app. Qed.

Definition bindable s x (to : bound) : Prop :=
  find_var s x = None /\
  match to with To_hole y => find_var s y = None /\ x <> y | To_value _ v => exists h a, shape_of v = Rigid h a end.

Lemma bind_ok n depth s a b rest x to :
  wf s -> bindable s x to ->
  (forall th, models th s -> (subst th (dside a) = subst th (dside b) <-> th x = subst th (dbound to))) ->
  (forall s' eqs, wf s' -> unify_ok s' eqs (unify n depth s' eqs)) ->
  unify_ok s ((a, b) :: rest)
    (match occurs n s x (side_of to) with Some false => unify n depth ((x, to) :: s) rest | Some true => Clashes | None => Spent end).
Proof.
  intros W [F Hto] Eq IH.
  destruct (occurs n s x (side_of to)) as [[|]|] eqn:O; simpl; auto.
  - apply (occurs_sound s W) in O. fold (dbound to) in O. destruct O as [O _]. specialize (O eq_refl).
    intros th Ms Q. apply sat_cons in Q as [Q _]. apply (Eq th Ms) in Q.
    rewrite <- (models_rs s th (dbound to) W Ms) in Q.
    revert Q. apply no_cycle; auto.
    destruct to as [ctx v|y]; unfold dbound; simpl.
    + destruct Hto as [h [a' S]]. rewrite (rs_rigid s ctx v h a' S). discriminate.
    + destruct Hto as [Fy N]. change (rs s (TV y)) with (res s y). rewrite (res_unbound s y W Fy). congruence.
  - apply (occurs_sound s W) in O. fold (dbound to) in O. destruct O as [_ O].
    assert (N : ~ In x (vars (rs s (dbound to)))) by (intro H; specialize (O H); discriminate).
    assert (W' : wf ((x, to) :: s)).
    { destruct to as [ctx v|y].
      - destruct Hto as [h [a' S]]. eapply wf_value; eauto.
      - destruct Hto as [Fy D]. constructor; auto. }
    specialize (IH _ rest W'). destruct (unify n depth ((x, to) :: s) rest) as [s''| |]; simpl in *; auto.
    + destruct IH as [W'' [[d ->] M]]. split; [|split]; auto.
      * exists (d ++ [(x, to)]). rewrite <- app_assoc. reflexivity.
      * intro th. rewrite M. unfold models at 1. rewrite Forall_cons_iff. cbn [fst snd]. fold (models th s).
        rewrite sat_cons. split.
        -- intros [[Hx Ms] Q]. repeat split; auto. apply Eq; auto.
        -- intros [Ms [Q R]]. repeat split; auto. apply Eq; auto.
    + intros th Ms Q. apply sat_cons in Q as [Q R]. apply (IH th); auto.
      unfold models. constructor; auto. cbn [fst snd]. apply Eq; auto.
Qed.

Theorem unify_correct fuel depth s eqs : wf s -> unify_ok s eqs (unify fuel depth s eqs).
Proof.
  revert s eqs; induction fuel as [|n IH]; intros s eqs W; [exact I|].
  destruct eqs as [|[a b] rest]; simpl.
  - split; [|split]; auto. exists []. reflexivity. intro th. split; [intro; split; auto; constructor | tauto].
  - pose proof (resolve_spec s a W) as Ra. pose proof (resolve_spec s b W) as Rb.
    assert (Drop : forall th, models th s -> (subst th (dside a) = subst th (dside b) <-> subst th (rs s (dside a)) = subst th (rs s (dside b)))).
    { intros th Ms. rewrite !(models_rs s th _ W Ms). reflexivity. }
    destruct (resolve s a) as [x|c1 v1 h xs], (resolve s b) as [y|c2 v2 k ys]; simpl in Ra, Rb.
    + destruct Ra as [Fx Ra], Rb as [Fy Rb]. destruct (same_var x y) eqn:E.
      * apply var_eq in E. subst y. apply (unify_ok_equiv s rest); [|apply IH; auto].
        intros th Ms. rewrite sat_cons, (Drop th Ms), Ra, Rb. tauto.
      * assert (D : x <> y) by (intro Q; apply var_eq in Q; congruence).
        destruct (Nat.leb (depth y) (depth x)).
        -- apply (bind_ok n depth s a b rest x (To_hole y)); auto. split; auto. intros th Ms. rewrite (Drop th Ms), Ra, Rb. reflexivity.
        -- apply (bind_ok n depth s a b rest y (To_hole x)); auto. split; auto. intros th Ms. rewrite (Drop th Ms), Ra, Rb. simpl. split; auto.
    + destruct Ra as [Fx Ra], Rb as [S Rb]. apply (bind_ok n depth s a b rest x (To_value c2 v2)); auto. split; eauto.
      intros th Ms. rewrite (Drop th Ms), Ra, Rb. unfold dbound. simpl. rewrite (models_rs s th _ W Ms). reflexivity.
    + destruct Ra as [S Ra], Rb as [Fy Rb]. apply (bind_ok n depth s a b rest y (To_value c1 v1)); auto. split; eauto.
      intros th Ms. rewrite (Drop th Ms), Ra, Rb. unfold dbound. simpl. rewrite (models_rs s th _ W Ms). split; auto.
    + destruct Ra as [S1 Ra], Rb as [S2 Rb]. rewrite (rs_rigid s c1 v1 h xs S1) in Ra. rewrite (rs_rigid s c2 v2 k ys S2) in Rb.
      destruct (Nat.eqb h k && Nat.eqb (length xs) (length ys)) eqn:E.
      * apply andb_prop in E as [E1 E2]. apply Nat.eqb_eq in E1, E2. subst k.
        apply (unify_ok_equiv s (map (fun e => (Of_value c1 (fst e), Of_value c2 (snd e))) (combine xs ys) ++ rest)); [|apply IH; auto].
        intros th Ms. rewrite sat_app, sat_cons, (Drop th Ms), Ra, Rb. simpl.
        assert (P : sat th (map (fun e => (Of_value c1 (fst e), Of_value c2 (snd e))) (combine xs ys)) <->
                    map (fun e => subst th (rs s (den c1 e))) xs = map (fun e => subst th (rs s (den c2 e))) ys).
        { rewrite (map_eq_combine _ _ xs ys E2). unfold sat. rewrite Forall_map. cbn [fst snd dside].
          split; apply Forall_impl; intros [p q]; cbn [fst snd]; rewrite !(models_rs s th _ W Ms); auto. }
        rewrite P, !map_map. split; [intros [Q R]; split; [f_equal|]; auto|intros [Q R]; split; auto; congruence].
      * simpl. intros th Ms Q. apply sat_cons in Q as [Q _]. apply (Drop th Ms) in Q. rewrite Ra, Rb in Q. simpl in Q.
        injection Q as Q1 Q2. rewrite Q1, Nat.eqb_refl in E. simpl in E.
        apply (f_equal (@length term)) in Q2. rewrite !length_map in Q2. rewrite Q2, Nat.eqb_refl in E. discriminate.
Qed.
(* ------------------------------------------------------------ the fuel *)

Lemma occurs_more n m s x y b : occurs n s x y = Some b -> n <= m -> occurs m s x y = Some b.
Proof.
  revert m x y b; induction n as [|n IH]; intros m x y b O L; [discriminate|].
  destruct m as [|m]; [lia|]. assert (L' : n <= m) by lia. simpl in *.
  destruct (resolve s y) as [c|ctx v h args]; auto. revert b O.
  induction args as [|a args IHa]; intros b O; simpl in *; auto.
  destruct (fold_right _ (Some false) args) as [[|]|] eqn:A.
  - rewrite (IHa true eq_refl). exact O.
  - rewrite (IHa false eq_refl). apply IH; auto.
  - destruct (occurs n s x (Of_value ctx a)) as [[|]|] eqn:O'; try discriminate. injection O as <-.
    rewrite (IH _ _ _ _ O' L').
    destruct (fold_right (fun a0 acc => match acc with Some true => Some true | Some false => occurs m s x (Of_value ctx a0)
                                                     | None => match occurs m s x (Of_value ctx a0) with Some true => Some true | _ => None end end)
                         (Some false) args) as [[|]|]; auto.
Qed.

(* More fuel never changes a finished unification. *)
Lemma unify_more n m depth s eqs : unify n depth s eqs <> Spent -> n <= m -> unify m depth s eqs = unify n depth s eqs.
Proof.
  revert m s eqs; induction n as [|n IH]; intros m s eqs NS L; [simpl in NS; congruence|].
  destruct m as [|m]; [lia|]. assert (L' : n <= m) by lia.
  destruct eqs as [|[a b] rest]; [reflexivity|]. simpl in *.
  destruct (resolve s a) as [x|c1 v1 h xs], (resolve s b) as [y|c2 v2 k ys];
    repeat match goal with
           | |- context [if ?c then _ else _] => destruct c
           | |- context [occurs n s ?x ?t] => let O := fresh "O" in destruct (occurs n s x t) as [[|]|] eqn:O;
                                              try (rewrite (occurs_more _ _ _ _ _ _ O L'))
           end; auto; try congruence; apply IH; auto.
Qed.

Definition eq_vars s (eqs : list (side * side)) : list var :=
  flat_map (fun e => vars (rs s (dside (fst e))) ++ vars (rs s (dside (snd e)))) eqs.
Definition eq_weight s (eqs : list (side * side)) : nat :=
  list_sum (map (fun e => tsize (rs s (dside (fst e))) + tsize (rs s (dside (snd e)))) eqs).
(* The variables the equations name, resolved: each binding takes one away. *)
Definition unsolved s eqs := length (nodup var_dec (eq_vars s eqs)).

Lemma unsolved_le s1 e1 s2 e2 : incl (eq_vars s1 e1) (eq_vars s2 e2) -> unsolved s1 e1 <= unsolved s2 e2.
Proof.
  intro I. apply NoDup_incl_length; [apply NoDup_nodup|]. intros w Hw. apply nodup_In. apply nodup_In in Hw. auto.
Qed.

Lemma unsolved_lt s1 e1 s2 e2 x : incl (eq_vars s1 e1) (eq_vars s2 e2) -> In x (eq_vars s2 e2) -> ~ In x (eq_vars s1 e1) ->
  unsolved s1 e1 < unsolved s2 e2.
Proof.
  intros I Hx Nx. unfold unsolved.
  apply Nat.le_lt_trans with (length (remove var_dec x (nodup var_dec (eq_vars s2 e2)))).
  - apply NoDup_incl_length; [apply NoDup_nodup|]. intros w Hw. apply nodup_In in Hw. apply in_in_remove.
    + intros ->. contradiction.
    + apply nodup_In. auto.
  - apply remove_length_lt. apply nodup_In. auto.
Qed.

Lemma vars_rs_cons s x to t w : In w (vars (rs ((x, to) :: s) t)) ->
  (In w (vars (rs s t)) /\ w <> x) \/ In w (vars (rs s (dbound to))).
Proof.
  rewrite rs_cons. intro H. apply vars_subst in H as [z [Hz Hw]]. unfold one in Hw.
  destruct (var_dec z x) as [->|D]; auto. destruct Hw as [<-|[]]. left. auto.
Qed.

Lemma unsolved_bind s x to a b rest :
  wf ((x, to) :: s) -> In x (eq_vars s [(a, b)]) -> incl (vars (rs s (dbound to))) (eq_vars s [(a, b)]) ->
  unsolved ((x, to) :: s) rest < unsolved s ((a, b) :: rest).
Proof.
  intros W Hx I. destruct (wf_inv _ _ _ W) as [_ [_ [N _]]].
  assert (Each : forall w, In w (eq_vars ((x, to) :: s) rest) -> In w (eq_vars s rest) /\ w <> x \/ In w (vars (rs s (dbound to)))).
  { intros w Hw. unfold eq_vars in Hw. apply in_flat_map in Hw as [e [He Hw]]. apply in_app_or in Hw as [Hw|Hw];
      apply vars_rs_cons in Hw as [[Hw D]|Hw]; auto; left; split; auto; apply in_flat_map; exists e; split; auto; apply in_or_app; auto. }
  assert (Split : forall w, In w (eq_vars s ((a, b) :: rest)) <-> In w (eq_vars s [(a, b)]) \/ In w (eq_vars s rest))
    by (intro; unfold eq_vars; simpl; rewrite !in_app_iff; simpl; tauto).
  apply (unsolved_lt _ _ _ _ x).
  - intros w Hw. apply Split. destruct (Each w Hw) as [[H _]|H]; auto.
  - apply Split. auto.
  - intro H. destruct (Each x H) as [[_ D]|H']; [congruence|contradiction].
Qed.

Lemma bind_finishes depth s x to rest :
  wf s -> bindable s x to ->
  (wf ((x, to) :: s) -> exists f, unify f depth ((x, to) :: s) rest <> Spent) ->
  exists F, forall n, F <= n ->
    match occurs n s x (side_of to) with Some false => unify n depth ((x, to) :: s) rest | Some true => Clashes | None => Spent end <> Spent.
Proof.
  intros W [F Hto] IH. set (T := S (tsize (rs s (dbound to)))).
  pose proof (occurs_finishes s W T x (side_of to) (Nat.lt_succ_diag_r _)) as O.
  destruct (occurs T s x (side_of to)) as [[|]|] eqn:E; [| |congruence].
  - exists T. intros n L. rewrite (occurs_more _ _ _ _ _ _ E L). discriminate.
  - pose proof (occurs_sound s W T x (side_of to) false E) as Q. fold (dbound to) in Q.
    assert (N : ~ In x (vars (rs s (dbound to)))) by (intro H; apply Q in H; discriminate).
    assert (W' : wf ((x, to) :: s)).
    { destruct to as [ctx v|y].
      - destruct Hto as [h [a' S]]. eapply wf_value; eauto.
      - destruct Hto as [Fy D]. constructor; auto. }
    destruct (IH W') as [f Hf]. exists (Nat.max T f). intros n L.
    rewrite (occurs_more T n _ _ _ _ E ltac:(lia)). rewrite (unify_more f n) by (auto; lia). exact Hf.
Qed.

Lemma weight_cons s a b rest : eq_weight s ((a, b) :: rest) = tsize (rs s (dside a)) + tsize (rs s (dside b)) + eq_weight s rest.
Proof. reflexivity. Qed.

Lemma weight_app s e1 e2 : eq_weight s (e1 ++ e2) = eq_weight s e1 + eq_weight s e2.
Proof. unfold eq_weight. rewrite map_app, list_sum_app. reflexivity. Qed.

Lemma weight_pairs s c1 c2 xs ys : length xs = length ys ->
  eq_weight s (map (fun e => (Of_value c1 (fst e), Of_value c2 (snd e))) (combine xs ys)) =
  list_sum (map (fun e => tsize (rs s (den c1 e))) xs) + list_sum (map (fun e => tsize (rs s (den c2 e))) ys).
Proof.
  revert ys; induction xs as [|p xs IH]; intros [|q ys] L; simpl in *; try discriminate; auto.
  injection L as L. unfold eq_weight in *. simpl. rewrite IH by auto. lia.
Qed.

(* Unification finishes: Martelli and Montanari's measure, the variables
   left unsolved and then the size of the equations, falls at each step. *)
Theorem unify_finishes depth s eqs : wf s -> exists fuel, unify fuel depth s eqs <> Spent.
Proof.
  intro W0.
  assert (Main : forall k s eqs, wf s -> unsolved s eqs <= k -> exists fuel, unify fuel depth s eqs <> Spent).
  { clear W0 s eqs. intro k. induction k as [k IHk] using lt_wf_ind. intros s0 e0 W0 K0.
    remember (eq_weight s0 e0) as w eqn:Ew. revert s0 e0 W0 K0 Ew.
    induction w as [w IHw] using lt_wf_ind. intros s e W K Ew. subst w.
    destruct e as [|[a b] rest]; [exists 1; simpl; discriminate|].
    pose proof (resolve_spec s a W) as Ra. pose proof (resolve_spec s b W) as Rb.
    assert (Va : incl (vars (rs s (dside a))) (eq_vars s [(a, b)])) by (intros w Hw; simpl; rewrite app_nil_r; apply in_or_app; auto).
    assert (Vb : incl (vars (rs s (dside b))) (eq_vars s [(a, b)])) by (intros w Hw; simpl; rewrite app_nil_r; apply in_or_app; auto).
    assert (Rest : incl (eq_vars s rest) (eq_vars s ((a, b) :: rest))) by (intros w Hw; simpl; apply in_or_app; auto).
    assert (Wrest : eq_weight s rest < eq_weight s ((a, b) :: rest)) by (rewrite weight_cons; pose proof (tsize_pos (rs s (dside a))); lia).
    assert (Bind : forall x to, bindable s x to -> In x (eq_vars s [(a, b)]) -> incl (vars (rs s (dbound to))) (eq_vars s [(a, b)]) ->
              exists F, forall n, F <= n ->
              match occurs n s x (side_of to) with Some false => unify n depth ((x, to) :: s) rest | Some true => Clashes | None => Spent end <> Spent).
    { intros x to B Hx I. apply bind_finishes; auto. intro W'.
      apply (IHk (unsolved ((x, to) :: s) rest)); auto.
      pose proof (unsolved_bind s x to a b rest W' Hx I). lia. }
    destruct (resolve s a) as [x|c1 v1 h xs] eqn:Ea, (resolve s b) as [y|c2 v2 k' ys] eqn:Eb; simpl in Ra, Rb.
    + destruct Ra as [Fx Ra], Rb as [Fy Rb].
      assert (Hx : In x (eq_vars s [(a, b)])) by (apply Va; rewrite Ra; left; auto).
      assert (Hy : In y (eq_vars s [(a, b)])) by (apply Vb; rewrite Rb; left; auto).
      destruct (same_var x y) eqn:E.
      * destruct (IHw (eq_weight s rest) Wrest s rest W) as [f Hf]; auto.
        { pose proof (unsolved_le _ _ _ _ Rest). lia. }
        exists (S f). simpl. rewrite Ea, Eb, E. exact Hf.
      * assert (D : x <> y) by (intro Q; apply var_eq in Q; congruence).
        destruct (Bind x (To_hole y)) as [F1 H1]; [split; auto| auto | |].
        { intros w Hw. apply Vb. rewrite Rb. change (rs s (dbound (To_hole y))) with (res s y) in Hw. rewrite (res_unbound s y W Fy) in Hw. exact Hw. }
        destruct (Bind y (To_hole x)) as [F2 H2]; [split; auto| auto | |].
        { intros w Hw. apply Va. rewrite Ra. change (rs s (dbound (To_hole x))) with (res s x) in Hw. rewrite (res_unbound s x W Fx) in Hw. exact Hw. }
        exists (S (Nat.max F1 F2)). simpl. rewrite Ea, Eb, E.
        destruct (Nat.leb (depth y) (depth x)); [apply H1|apply H2]; lia.
    + destruct Ra as [Fx Ra], Rb as [Sh Rb].
      destruct (Bind x (To_value c2 v2)) as [F1 H1]; [split; eauto| | |].
      { apply Va. rewrite Ra. left. auto. }
      { intros w Hw. apply Vb. rewrite Rb. exact Hw. }
      exists (S F1). simpl. rewrite Ea, Eb. apply H1. lia.
    + destruct Ra as [Sh Ra], Rb as [Fy Rb].
      destruct (Bind y (To_value c1 v1)) as [F1 H1]; [split; eauto| | |].
      { apply Vb. rewrite Rb. left. auto. }
      { intros w Hw. apply Va. rewrite Ra. exact Hw. }
      exists (S F1). simpl. rewrite Ea, Eb. apply H1. lia.
    + destruct Ra as [S1 Ra], Rb as [S2 Rb]. rewrite (rs_rigid s c1 v1 h xs S1) in Ra. rewrite (rs_rigid s c2 v2 k' ys S2) in Rb.
      destruct (Nat.eqb h k' && Nat.eqb (length xs) (length ys)) eqn:E.
      * apply andb_prop in E as [E1 E2]. apply Nat.eqb_eq in E2.
        set (ps := map (fun e => (Of_value c1 (fst e), Of_value c2 (snd e))) (combine xs ys)).
        assert (Lw : eq_weight s (ps ++ rest) < eq_weight s ((a, b) :: rest)).
        { rewrite weight_app, weight_cons, Ra, Rb. unfold ps. rewrite (weight_pairs s c1 c2 xs ys E2). simpl. rewrite !map_map. lia. }
        destruct (IHw _ Lw s (ps ++ rest) W) as [f Hf]; auto.
        { enough (incl (eq_vars s (ps ++ rest)) (eq_vars s ((a, b) :: rest))) by (pose proof (unsolved_le _ _ _ _ H); lia).
          intros w Hw. unfold eq_vars in Hw. rewrite flat_map_app in Hw. apply in_app_or in Hw as [Hw|Hw]; [|apply Rest; exact Hw].
          unfold ps in Hw. rewrite flat_map_map in Hw. apply in_flat_map in Hw as [[p q] [Hpq Hw]]. cbn [fst snd dside] in Hw.
          pose proof (in_combine_l _ _ _ _ Hpq) as Hp. pose proof (in_combine_r _ _ _ _ Hpq) as Hq.
          simpl. apply in_or_app. left. rewrite Ra, Rb. simpl. rewrite !flat_map_map.
          apply in_app_or in Hw as [Hw|Hw]; apply in_or_app; [left|right]; apply in_flat_map; eauto. }
        exists (S f). simpl. rewrite Ea, Eb, E1, (proj2 (Nat.eqb_eq _ _) E2). exact Hf.
      * exists 1. simpl. rewrite Ea, Eb, E. discriminate. }
  exact (Main _ s eqs W0 (le_n _)).
Qed.
(* ------------------------------------------------------------ how much fuel is enough *)

(* Martelli and Montanari's measure, counted: values no wider than [n],
   a store that multiplies a size by at most [p]; a binding multiplies it
   by [p * n] more, and lengthens each equation by at most that. *)
Lemma tsize_subst_one x u t : 1 <= tsize u -> tsize (subst (one x u) t) <= tsize t * tsize u.
Proof.
  intro U. induction t as [z|h ts IH] using term_rect'; simpl.
  - unfold one. destruct (var_dec z x); simpl; lia.
  - rewrite map_map.
    assert (list_sum (map (fun t => tsize (subst (one x u) t)) ts) <= list_sum (map tsize ts) * tsize u).
    { induction IH as [|t ts Ht IH' IHts]; simpl; [lia|]. rewrite Nat.mul_add_distr_r. lia. }
    nia.
Qed.

Lemma rs_size n s t : (forall x b, In (x, b) s -> tsize (dbound b) <= n) -> tsize (rs s t) <= tsize t * growth n s.
Proof.
  revert t. induction s as [|[x b] s IH]; intros t B.
  - unfold rs. simpl. rewrite subst_var. lia.
  - rewrite rs_cons.
    assert (Bs : forall x b, In (x, b) s -> tsize (dbound b) <= n) by (intros x0 b0 H; apply (B x0 b0); right; exact H).
    pose proof (IH t Bs) as H1. pose proof (IH (dbound b) Bs) as H2. pose proof (B x b (or_introl eq_refl)) as Hb.
    pose proof (tsize_subst_one x (rs s (dbound b)) (rs s t) (tsize_pos _)) as H3.
    cbn [growth]. set (g := growth n s) in *.
    assert (tsize (rs s (dbound b)) <= n * g) by nia.
    assert (tsize (rs s t) * tsize (rs s (dbound b)) <= (tsize t * g) * (n * g)) by (apply Nat.mul_le_mono; auto).
    nia.
Qed.

Lemma walk_value fuel s z ctx v h a : walk fuel s z = At_term ctx v h a -> exists y, In (y, To_value ctx v) s.
Proof.
  revert z; induction fuel as [|k IH]; intro z; simpl; [discriminate|].
  destruct (find_var s z) as [[ctx' w|y]|] eqn:F; [| |discriminate].
  - destruct (shape_of w) as [c|h' a'] eqn:S; [apply IH|].
    intro Q. injection Q as <- <- _ _. exists z. apply find_var_in. exact F.
  - apply IH.
Qed.

(* No value a unification reaches is wider than those it was given. *)
Definition small n (s : list (var * bound)) (eqs : list (side * side)) : Prop :=
  (forall x b, In (x, b) s -> tsize (dbound b) <= n) /\ (forall a b, In (a, b) eqs -> tsize (dside a) <= n /\ tsize (dside b) <= n).

Lemma resolve_small n s x ctx v h a : (forall x b, In (x, b) s -> tsize (dbound b) <= n) -> tsize (dside x) <= n ->
  resolve s x = At_term ctx v h a -> tsize (den ctx v) <= n.
Proof.
  intros B X. destruct x as [c|ctx' w]; unfold resolve.
  - intro E. destruct (walk_value _ _ _ _ _ _ _ E) as [y Hy]. exact (B _ _ Hy).
  - destruct (shape_of w) as [c|h' a'] eqn:S.
    + intro E. destruct (walk_value _ _ _ _ _ _ _ E) as [y Hy]. exact (B _ _ Hy).
    + intro Q. injection Q as <- <- _ _. exact X.
Qed.

Lemma vars_tsize t : length (vars t) <= tsize t.
Proof.
  induction t as [z|h ts IH] using term_rect'; simpl; [lia|].
  induction IH as [|t ts Ht IH' IHts]; simpl; [lia|]. rewrite length_app. lia.
Qed.

Lemma unsolved_weight s eqs : unsolved s eqs <= eq_weight s eqs.
Proof.
  unfold unsolved. eapply Nat.le_trans; [apply NoDup_incl_length; [apply NoDup_nodup|]|].
  - intros w Hw. apply nodup_In in Hw. exact Hw.
  - unfold eq_vars, eq_weight. induction eqs as [|[a b] r IH]; simpl; [lia|].
    rewrite !length_app. pose proof (vars_tsize (rs s (dside a))). pose proof (vars_tsize (rs s (dside b))). lia.
Qed.

Lemma length_weight s eqs : length eqs <= eq_weight s eqs.
Proof.
  unfold eq_weight. induction eqs as [|[a b] r IH]; simpl; [lia|].
  pose proof (tsize_pos (rs s (dside a))). lia.
Qed.

Lemma weight_bound n p s eqs : (forall a b, In (a, b) eqs -> tsize (dside a) <= n /\ tsize (dside b) <= n) ->
  (forall t, tsize (rs s t) <= tsize t * p) -> eq_weight s eqs <= length eqs * (2 * (n * p)).
Proof.
  intros E G. unfold eq_weight. induction eqs as [|[a b] r IH]; simpl; [lia|].
  destruct (E a b (or_introl eq_refl)) as [Ea Eb].
  pose proof (G (dside a)) as Ga. pose proof (G (dside b)) as Gb.
  assert (tsize (dside a) * p <= n * p) by (apply Nat.mul_le_mono_r; exact Ea).
  assert (tsize (dside b) * p <= n * p) by (apply Nat.mul_le_mono_r; exact Eb).
  assert (IH' : list_sum (map (fun e => tsize (rs s (dside (fst e))) + tsize (rs s (dside (snd e)))) r) <= length r * (2 * (n * p)))
    by (apply IH; intros; apply E; right; auto).
  lia.
Qed.

Lemma steps_for_mono n k w w' p p' : w <= w' -> p <= p' -> steps_for n k w p <= steps_for n k w' p'.
Proof.
  revert w w' p p'; induction k as [|k IH]; intros w w' p p' Hw Hp; cbn [steps_for]; [lia|].
  assert (Pp : p * p * n <= p' * p' * n) by (apply Nat.mul_le_mono_r; apply Nat.mul_le_mono; auto).
  assert (Pw : w * (2 * (n * (p * p * n))) <= w' * (2 * (n * (p' * p' * n)))) by (apply Nat.mul_le_mono; auto; nia).
  pose proof (IH _ _ _ _ Pw Pp). assert (n * p <= n * p') by (apply Nat.mul_le_mono_l; auto). lia.
Qed.

Lemma steps_for_lt n k w w' p : w < w' -> steps_for n k w p < steps_for n k w' p.
Proof.
  intro L. destruct k as [|k]; cbn [steps_for]; [lia|].
  pose proof (steps_for_mono n k (w * (2 * (n * (p * p * n)))) (w' * (2 * (n * (p * p * n)))) (p * p * n) (p * p * n)) as M.
  assert (w * (2 * (n * (p * p * n))) <= w' * (2 * (n * (p * p * n)))) by (apply Nat.mul_le_mono_r; lia).
  specialize (M H (le_n _)). lia.
Qed.

Lemma steps_for_ge n k w p : S w <= steps_for n k w p.
Proof. destruct k; cbn [steps_for]; lia. Qed.

Lemma in_unsolved s eqs x : In x (eq_vars s eqs) -> 1 <= unsolved s eqs.
Proof.
  intro H. unfold unsolved. destruct (nodup var_dec (eq_vars s eqs)) eqn:E; simpl; [|lia].
  assert (In x (nodup var_dec (eq_vars s eqs))) by (apply nodup_In; exact H). rewrite E in H0. contradiction.
Qed.

(* A unification given [steps_for] of its measure finishes. *)
Theorem unify_steps depth n : 1 <= n -> forall k w p s eqs, wf s -> small n s eqs ->
  (forall t, tsize (rs s t) <= tsize t * p) -> unsolved s eqs <= k -> eq_weight s eqs <= w ->
  forall f, steps_for n k w p <= f -> unify f depth s eqs <> Spent.
Proof.
  intros N1 k. induction k as [|k IHk]; intro w; induction w as [w IHw] using lt_wf_ind;
    intros p s e W [Sb Se] G K Wt f F.
  all: destruct f as [|f]; [match goal with F : steps_for _ ?kk _ _ <= _ |- _ => pose proof (steps_for_ge n kk w p) end; lia|].
  all: destruct e as [|[a b] rest]; [cbn [unify]; discriminate|].
  all: pose proof (resolve_spec s a W) as Ra; pose proof (resolve_spec s b W) as Rb.
  all: destruct (Se a b (or_introl eq_refl)) as [Na Nb].
  all: assert (Va : incl (vars (rs s (dside a))) (eq_vars s [(a, b)])) by (intros w' Hw; simpl; rewrite app_nil_r; apply in_or_app; auto).
  all: assert (Vb : incl (vars (rs s (dside b))) (eq_vars s [(a, b)])) by (intros w' Hw; simpl; rewrite app_nil_r; apply in_or_app; auto).
  all: assert (One : incl (eq_vars s [(a, b)]) (eq_vars s ((a, b) :: rest))) by (intros w' Hw; simpl in *; rewrite app_nil_r in Hw; apply in_or_app; auto).
  all: assert (Rest : incl (eq_vars s rest) (eq_vars s ((a, b) :: rest))) by (intros w' Hw; simpl; apply in_or_app; auto).
  all: assert (Wrest : eq_weight s rest < eq_weight s ((a, b) :: rest)) by (rewrite weight_cons; pose proof (tsize_pos (rs s (dside a))); lia).
  all: assert (Small_rest : small n s rest) by (split; auto; intros a' b' H; apply Se; right; exact H).
  (* every step but a binding: the measure falls *)
  all: assert (Next : forall e', eq_weight s e' < eq_weight s ((a, b) :: rest) -> small n s e' ->
                       incl (eq_vars s e') (eq_vars s ((a, b) :: rest)) -> unify f depth s e' <> Spent)
         by (intros e' L Sm I; apply (IHw (pred w)) with (p := p); auto;
             [lia | pose proof (unsolved_le _ _ _ _ I); lia | lia
             | match goal with |- steps_for _ ?kk _ _ <= _ => pose proof (steps_for_lt n kk (pred w) w p ltac:(lia)) end; lia]).
  (* a binding: one variable fewer *)
  all: assert (Bind : forall x to, bindable s x to -> In x (eq_vars s [(a, b)]) -> incl (vars (rs s (dbound to))) (eq_vars s [(a, b)]) ->
                       tsize (dbound to) <= n ->
                       match occurs f s x (side_of to) with Some false => unify f depth ((x, to) :: s) rest | Some true => Clashes | None => Spent end <> Spent).
  1: { intros x to _ Hx. pose proof (in_unsolved _ _ x (One x Hx)). lia. }
  2: { intros x to [Fx Hto] Hx I Nt.
       assert (Tocc : tsize (rs s (dside (side_of to))) < f).
       { pose proof (G (dbound to)) as Gt. assert (tsize (dbound to) * p <= n * p) by (apply Nat.mul_le_mono_r; exact Nt).
         cbn [steps_for] in F. unfold dbound in *. lia. }
       pose proof (occurs_finishes s W f x (side_of to) Tocc) as O.
       destruct (occurs f s x (side_of to)) as [[|]|] eqn:E; [discriminate| |congruence].
       pose proof (occurs_sound s W f x (side_of to) false E) as Q. fold (dbound to) in Q.
       assert (Nx : ~ In x (vars (rs s (dbound to)))) by (intro H; apply Q in H; discriminate).
       assert (W' : wf ((x, to) :: s)).
       { destruct to as [ctx v|y].
         - destruct Hto as [h [a' S]]. eapply wf_value; eauto.
         - destruct Hto as [Fy D]. constructor; auto. }
       set (p' := p * p * n).
       assert (G' : forall t, tsize (rs ((x, to) :: s) t) <= tsize t * p').
       { intro t. rewrite rs_cons. pose proof (tsize_subst_one x (rs s (dbound to)) (rs s t) (tsize_pos _)) as H3.
         pose proof (G t) as H1. pose proof (G (dbound to)) as H2.
         assert (tsize (rs s (dbound to)) <= n * p) by nia.
         assert (tsize (rs s t) * tsize (rs s (dbound to)) <= (tsize t * p) * (n * p)) by (apply Nat.mul_le_mono; auto).
         unfold p'. nia. }
       apply (IHk (w * (2 * (n * p'))) p' ((x, to) :: s) rest W').
       - split.
         + intros x0 b0 [Q0|H0]; [injection Q0 as <- <-; exact Nt|exact (Sb x0 b0 H0)].
         + intros a' b' H. apply Se. right. exact H.
       - exact G'.
       - pose proof (unsolved_bind s x to a b rest W' Hx I). lia.
       - pose proof (weight_bound n p' ((x, to) :: s) rest (proj2 Small_rest) G').
         pose proof (length_weight s ((a, b) :: rest)). simpl in H0.
         assert (length rest * (2 * (n * p')) <= w * (2 * (n * p'))) by (apply Nat.mul_le_mono_r; lia). lia.
       - cbn [steps_for] in F. unfold p'. lia. }
  all: cbn [unify].
  all: destruct (resolve s a) as [x|c1 v1 h xs] eqn:Ea, (resolve s b) as [y|c2 v2 k' ys] eqn:Eb; simpl in Ra, Rb.
  (* two variables *)
  1, 5: destruct Ra as [Fx Ra], Rb as [Fy Rb];
        assert (Hx : In x (eq_vars s [(a, b)])) by (apply Va; rewrite Ra; left; auto);
        assert (Hy : In y (eq_vars s [(a, b)])) by (apply Vb; rewrite Rb; left; auto);
        destruct (same_var x y) eqn:E; [apply Next; [exact Wrest|exact Small_rest|exact Rest]|];
        assert (D : x <> y) by (intro Q; apply var_eq in Q; congruence);
        destruct (Nat.leb (depth y) (depth x));
        [ apply Bind; [split; [exact Fx|split; [exact Fy|exact D]] | exact Hx
                      | intros w' Hw; apply Vb; rewrite Rb; change (rs s (dbound (To_hole y))) with (res s y) in Hw; rewrite (res_unbound s y W Fy) in Hw; exact Hw
                      | cbn; lia ]
        | apply Bind; [split; [exact Fy|split; [exact Fx|intro Q; apply D; symmetry; exact Q]] | exact Hy
                      | intros w' Hw; apply Va; rewrite Ra; change (rs s (dbound (To_hole x))) with (res s x) in Hw; rewrite (res_unbound s x W Fx) in Hw; exact Hw
                      | cbn; lia ] ].
  (* a variable and a value *)
  1, 4: destruct Ra as [Fx Ra], Rb as [Sh Rb]; apply Bind;
        [ split; eauto | apply Va; rewrite Ra; left; auto | intros w' Hw; apply Vb; rewrite Rb; exact Hw
        | exact (resolve_small n s b c2 v2 k' ys Sb Nb Eb) ].
  1, 3: destruct Ra as [Sh Ra], Rb as [Fy Rb]; apply Bind;
        [ split; eauto | apply Vb; rewrite Rb; left; auto | intros w' Hw; apply Va; rewrite Ra; exact Hw
        | exact (resolve_small n s a c1 v1 h xs Sb Na Ea) ].
  (* two values *)
  all: destruct Ra as [S1 Ra], Rb as [S2 Rb].
  all: pose proof (resolve_small n s a c1 v1 h xs Sb Na Ea) as N1'; pose proof (resolve_small n s b c2 v2 k' ys Sb Nb Eb) as N2'.
  all: rewrite (rs_rigid s c1 v1 h xs S1) in Ra; rewrite (rs_rigid s c2 v2 k' ys S2) in Rb.
  all: destruct (Nat.eqb h k' && Nat.eqb (length xs) (length ys)) eqn:E; [|discriminate].
  all: apply andb_prop in E as [E1 E2]; apply Nat.eqb_eq in E2.
  all: set (ps := map (fun e => (Of_value c1 (fst e), Of_value c2 (snd e))) (combine xs ys)).
  all: apply Next.
  all: try (rewrite weight_app, weight_cons, Ra, Rb; unfold ps; rewrite (weight_pairs s c1 c2 xs ys E2); simpl; rewrite !map_map; lia).
  all: try (split; [exact Sb|]; intros a' b' H; apply in_app_or in H as [H|H]; [|apply Se; right; exact H];
            unfold ps in H; apply in_map_iff in H as [[q r] [Q Hqr]]; injection Q as <- <-; cbn [dside];
            pose proof (in_combine_l _ _ _ _ Hqr) as Hq; pose proof (in_combine_r _ _ _ _ Hqr) as Hr;
            rewrite (den_rigid c1 v1 h xs S1) in N1'; rewrite (den_rigid c2 v2 k' ys S2) in N2'; simpl in N1', N2';
            split; [ assert (tsize (den c1 q) <= list_sum (map tsize (map (den c1) xs))) by (apply list_sum_in; apply in_map; apply in_map; exact Hq); lia
                   | assert (tsize (den c2 r) <= list_sum (map tsize (map (den c2) ys))) by (apply list_sum_in; apply in_map; apply in_map; exact Hr); lia ]).
  all: intros w' Hw; unfold eq_vars in Hw; rewrite flat_map_app in Hw; apply in_app_or in Hw as [Hw|Hw]; [|apply Rest; exact Hw];
       unfold ps in Hw; rewrite flat_map_map in Hw; apply in_flat_map in Hw as [[q r] [Hqr Hw]]; cbn [fst snd dside] in Hw;
       pose proof (in_combine_l _ _ _ _ Hqr) as Hq; pose proof (in_combine_r _ _ _ _ Hqr) as Hr;
       simpl; apply in_or_app; left; rewrite Ra, Rb; simpl; rewrite !flat_map_map;
       apply in_app_or in Hw as [Hw|Hw]; apply in_or_app; [left|right]; apply in_flat_map; eauto.
Qed.


(* ------------------------------------------------------------ the outcomes *)

Lemma wf_suffix d s : wf (d ++ s) -> wf s.
Proof. induction d as [|[x b] d IH]; simpl; auto. intro W. apply IH. apply (wf_inv _ _ _ W). Qed.

Lemma models_app th d s : models th (d ++ s) <-> models th d /\ models th s.
Proof. unfold models. apply Forall_app. Qed.

(* Two finished outcomes alike: both clashes, or two stores with the same unifiers. *)
Definition alike (r1 r2 : unified) : Prop :=
  match r1, r2 with
  | Clashes, Clashes => True
  | Solved a, Solved b => forall th, models th a <-> models th b
  | _, _ => False
  end.

Lemma solved_has_unifier s eqs s' : wf s -> unify_ok s eqs (Solved s') -> exists th, models th s /\ sat th eqs.
Proof. intros W [W' [_ M]]. exists (res s'). apply M. apply res_models. exact W'. Qed.

(* The outcome of unification depends only on the unifiers of the store
   and of the equations: not on their order, their repetitions, the fuel
   or which of two variables is bound. *)
Theorem unify_order_free f1 f2 d1 d2 s1 s2 e1 e2 :
  wf s1 -> wf s2 -> (forall th, models th s1 <-> models th s2) -> (forall th, sat th e1 <-> sat th e2) ->
  unify f1 d1 s1 e1 <> Spent -> unify f2 d2 s2 e2 <> Spent -> alike (unify f1 d1 s1 e1) (unify f2 d2 s2 e2).
Proof.
  intros W1 W2 Ms Es N1 N2.
  pose proof (unify_correct f1 d1 s1 e1 W1) as C1. pose proof (unify_correct f2 d2 s2 e2 W2) as C2.
  destruct (unify f1 d1 s1 e1) as [a| |], (unify f2 d2 s2 e2) as [b| |]; simpl in *; try congruence; auto.
  - intro th. destruct C1 as [_ [_ M1]], C2 as [_ [_ M2]]. rewrite M1, M2, Ms, Es. reflexivity.
  - destruct (solved_has_unifier _ _ _ W1 C1) as [th [M E]]. apply (C2 th); [apply Ms|apply Es]; auto.
  - destruct (solved_has_unifier _ _ _ W2 C2) as [th [M E]]. apply (C1 th); [apply Ms|apply Es]; auto.
Qed.

Lemma sat_perm th e1 e2 : Permutation e1 e2 -> sat th e1 -> sat th e2.
Proof. intros P. unfold sat. rewrite !Forall_forall. intros H e He. apply H. apply (Permutation_in e (Permutation_sym P)). exact He. Qed.

Lemma sat_incl th e1 e2 : incl e1 e2 -> sat th e2 -> sat th e1.
Proof. unfold sat. rewrite !Forall_forall. intros I H e He. apply H. apply I. exact He. Qed.

(* Read as a multiset of equations, the outcome is the same. *)
Corollary unify_permutation f1 f2 d1 d2 s e1 e2 :
  wf s -> Permutation e1 e2 -> unify f1 d1 s e1 <> Spent -> unify f2 d2 s e2 <> Spent ->
  alike (unify f1 d1 s e1) (unify f2 d2 s e2).
Proof.
  intros W P. apply unify_order_free; auto; [reflexivity|].
  intro th. split; apply sat_perm; auto. apply Permutation_sym. exact P.
Qed.

(* As the store and the equations grow, a clash stays a clash, and a
   solution only gains bindings that hold. *)
Theorem unify_grows f1 f2 d1 d2 s1 s2 e1 e2 :
  wf s1 -> wf s2 -> (forall th, models th s2 -> models th s1) -> (forall th, sat th e2 -> sat th e1) ->
  unify f2 d2 s2 e2 <> Spent ->
  match unify f1 d1 s1 e1, unify f2 d2 s2 e2 with
  | Clashes, r => r = Clashes
  | Solved a, Solved b => forall th, models th b -> models th a
  | _, _ => True
  end.
Proof.
  intros W1 W2 Ms Es N2.
  pose proof (unify_correct f1 d1 s1 e1 W1) as C1. pose proof (unify_correct f2 d2 s2 e2 W2) as C2.
  destruct (unify f1 d1 s1 e1) as [a| |], (unify f2 d2 s2 e2) as [b| |]; simpl in *; try congruence; auto.
  - intros th Mb. destruct C1 as [_ [_ M1]], C2 as [_ [_ M2]]. apply M2 in Mb as [Mb Eb]. apply M1. auto.
  - destruct (solved_has_unifier _ _ _ W2 C2) as [th [M E]]. exfalso. apply (C1 th); auto.
Qed.

(* What equations add to a store: the bindings at its head. *)
Definition added_to (s s' : list (var * bound)) := firstn (length s' - length s) s'.

(* No binding is added exactly where the store already entails the equations. *)
Theorem entailed_adds_nothing f d s eqs s' :
  wf s -> unify f d s eqs = Solved s' -> (added_to s s' = [] <-> forall th, models th s -> sat th eqs).
Proof.
  intros W U. pose proof (unify_correct f d s eqs W) as C. rewrite U in C. destruct C as [W' [[a ->] M]].
  unfold added_to. rewrite length_app, Nat.add_sub, firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all.
  split.
  - intros -> th Ms. apply M. exact Ms.
  - intro E. destruct a as [|e a] using rev_ind; auto. clear IHa. exfalso. destruct e as [y b].
    rewrite <- app_assoc in *. simpl in *.
    assert (Wy : wf ((y, b) :: s)) by exact (wf_suffix _ _ W').
    destruct (wf_inv _ _ _ Wy) as [_ [Fy [_ [U' _]]]].
    assert (Mr : models (res s) (a ++ (y, b) :: s)) by (apply M; split; [apply res_models|apply E]; auto; apply res_models; auto).
    apply models_app in Mr as [_ Mr]. inversion Mr as [|e l Hy _]; subst. cbn [fst snd] in Hy.
    rewrite (res_unbound s y W Fy) in Hy. apply U'. symmetry. exact Hy.
Qed.

(* So whether the store entails the equations follows its unifiers, and
   stays entailed as the store grows. *)
Corollary entailed_grows f1 f2 d1 d2 s1 s2 eqs s1' :
  wf s1 -> wf s2 -> (forall th, models th s2 -> models th s1) ->
  unify f1 d1 s1 eqs = Solved s1' -> added_to s1 s1' = [] -> unify f2 d2 s2 eqs <> Spent ->
  exists s2', unify f2 d2 s2 eqs = Solved s2' /\ added_to s2 s2' = [].
Proof.
  intros W1 W2 Ms U1 A1 N2. pose proof (proj1 (entailed_adds_nothing _ _ _ _ _ W1 U1) A1) as E.
  pose proof (unify_correct f2 d2 s2 eqs W2) as C2.
  destruct (unify f2 d2 s2 eqs) as [b| |] eqn:U2; [|exfalso|congruence].
  - exists b. split; auto. apply (entailed_adds_nothing _ _ _ _ _ W2 U2). intros th M. apply E, Ms, M.
  - apply (C2 (res s2)); [apply res_models; auto|]. apply E, Ms, res_models, W2.
Qed.

(* The rigid head a variable leads to under a store. *)
Definition head_of (s : list (var * bound)) (c : var) : option nat :=
  match walk (S (length s)) s c with At_term _ _ h _ => Some h | At_hole _ => None end.

Lemma head_of_res s c h : wf s -> head_of s c = Some h <-> exists ts, res s c = TF h ts.
Proof.
  intro W. unfold head_of. pose proof (walk_enough s (S (length s)) c W (le_n _)) as R.
  destruct (walk (S (length s)) s c) as [c'|ctx v h' a]; simpl in R.
  - destruct R as [_ ->]. split; [discriminate|intros [ts T]; discriminate].
  - destruct R as [S R]. rewrite R, (rs_rigid s ctx v h' a S). split.
    + intro E. injection E as <-. eauto.
    + intros [ts T]. injection T as <- _. reflexivity.
Qed.

(* A head once had is kept as the store grows, and is the same in every order. *)
Theorem head_grows s1 s2 c h :
  wf s1 -> wf s2 -> (forall th, models th s2 -> models th s1) -> head_of s1 c = Some h -> head_of s2 c = Some h.
Proof.
  intros W1 W2 Ms H. apply head_of_res in H as [ts T]; auto. apply head_of_res; auto.
  rewrite <- (models_res s1 (res s2) W1 (Ms _ (res_models s2 W2)) c), T. simpl. eauto.
Qed.

(* The occurs check reads the store's unifiers: whether [x] occurs, up
   to the variables [x] resolves to, in what a side resolves to. *)
Theorem occurs_order_free s1 s2 x y :
  wf s1 -> wf s2 -> (forall th, models th s1 <-> models th s2) ->
  (exists w, In w (vars (rs s1 (dside y))) /\ res s1 x = TV w) ->
  exists w, In w (vars (rs s2 (dside y))) /\ res s2 x = TV w.
Proof.
  intros W1 W2 Ms [w [Hw Hx]].
  assert (F : forall z, subst (res s1) (res s2 z) = res s1 z) by (apply models_res; auto; apply Ms; apply res_models; auto).
  assert (G : forall z, subst (res s2) (res s1 z) = res s2 z) by (apply models_res; auto; apply Ms; apply res_models; auto).
  assert (Fw : res s1 w = TV w) by (apply res_unbound; auto; apply (vars_rs_unbound s1 _ _ W1 Hw)).
  pose proof (F w) as Q. rewrite Fw in Q. destruct (res s2 w) as [w'|] eqn:E2; [|discriminate].
  exists w'. split.
  - assert (E : rs s2 (dside y) = subst (res s2) (rs s1 (dside y))).
    { unfold rs at 2. rewrite subst_subst. unfold rs. apply subst_ext. intros; symmetry; apply G. }
    rewrite E. apply vars_subst. exists w. rewrite E2. split; [exact Hw|left; reflexivity].
  - rewrite <- G, Hx. simpl. exact E2.
Qed.
(* ------------------------------------------------------------ what a read waits on *)

Lemma find_var_app d s x : find_var (d ++ s) x = match find_var d x with Some b => Some b | None => find_var s x end.
Proof. induction d as [|[y b] d IH]; simpl; auto. destruct (same_var y x); auto. Qed.

Lemma keys_unbound d s x b : wf (d ++ s) -> In (x, b) d -> find_var s x = None.
Proof.
  induction d as [|[y c] d IH]; simpl; [intros _ []|]. intros W [E|H].
  - injection E as -> ->. destruct (wf_inv _ _ _ W) as [_ [F _]]. rewrite find_var_app in F. destruct (find_var d x); congruence.
  - apply IH; auto. apply (wf_inv _ _ _ W).
Qed.

(* The holes the bindings [d] added to [s] name: each variable bound, and
   the variables of what it resolves to. *)
Definition named_vars (s d : list (var * bound)) : list var :=
  flat_map (fun e => fst e :: vars (rs (d ++ s) (dbound (snd e)))) d.

Lemma named_vars_touched s d w : wf (d ++ s) ->
  In w (named_vars s d) <-> touched (res s) (res (d ++ s)) w.
Proof.
  intro W. pose proof (wf_suffix _ _ W) as Ws. pose proof (res_models _ W) as M. unfold models in M. rewrite Forall_forall in M.
  assert (Moved : forall x, moved (res s) (res (d ++ s)) x <-> exists b, In (x, b) d).
  { intro x. split.
    - intros [N B]. destruct (find_var s x) eqn:Fs; [exfalso; apply (res_bound s x Ws); congruence|].
      destruct (find_var (d ++ s) x) eqn:F; [|rewrite (res_unbound _ x W F) in B; congruence].
      rewrite find_var_app, Fs in F. destruct (find_var d x) eqn:Fd; [|discriminate]. injection F as ->.
      exists b. apply find_var_in. exact Fd.
    - intros [b Hb]. split.
      + apply res_unbound; auto. apply (keys_unbound d s x b W Hb).
      + apply res_bound; auto. rewrite find_var_app. destruct (find_var d x) eqn:Fd; [congruence|].
        exfalso. clear -Fd Hb. induction d as [|[y c] d IH]; simpl in *; [contradiction|].
        destruct (same_var y x) eqn:E; [discriminate|]. destruct Hb as [Q|Q]; [injection Q as -> ->; rewrite (proj2 (var_eq x x) eq_refl) in E; discriminate|auto]. }
  assert (Img : forall x b, In (x, b) d -> res (d ++ s) x = rs (d ++ s) (dbound b)).
  { intros x b Hb. apply (M (x, b)). apply in_or_app. left. exact Hb. }
  unfold named_vars, touched. rewrite in_flat_map. split.
  - intros [[x b] [Hb [Q|Hw]]]; cbn [fst snd] in *; [subst w; left; apply Moved; eauto|]. right. exists x. split; [apply Moved; eauto|]. rewrite (Img x b Hb). exact Hw.
  - intros [Hw|[v [Hv Hw]]].
    + apply Moved in Hw as [b Hb]. exists (w, b). split; auto. left. reflexivity.
    + apply Moved in Hv as [b Hb]. exists (v, b). split; auto. right. cbn [snd]. rewrite <- (Img v b Hb). exact Hw.
Qed.

(* What a read waits on is the same in every order up to the classes of
   the store it is read against: each hole one order names is bound, in
   the other order's store, with a hole that order names. *)
Theorem named_up_to_class s1 s2 d1 d2 w :
  wf (d1 ++ s1) -> wf (d2 ++ s2) -> (forall th, models th s1 <-> models th s2) ->
  (forall th, models th (d1 ++ s1) <-> models th (d2 ++ s2)) ->
  In w (named_vars s1 d1) -> exists y, In y (named_vars s2 d2) /\ res (d2 ++ s2) w = res (d2 ++ s2) y.
Proof.
  intros W1 W2 Ms Md Hw. pose proof (wf_suffix _ _ W1) as Ws1. pose proof (wf_suffix _ _ W2) as Ws2.
  apply named_vars_touched in Hw; auto.
  destruct (touched_class (res (d1 ++ s1)) (res (d2 ++ s2)) (res s1) (res s2)) with (w := w) as [y [Ty Ey]]; auto.
  - intro z. apply models_res; auto. apply Md. apply res_models. auto.
  - intro z. apply models_res; auto. apply Md. apply res_models. auto.
  - intro z. apply models_res; auto. apply Ms. apply res_models. auto.
  - intro z. apply models_res; auto. apply (proj2 (proj1 (models_app _ _ _) (res_models _ W2))).
  - intros z q Hq. pose proof (vars_res_unbound _ _ _ W1 Hq) as F.
    split; [apply res_unbound; auto|]. apply res_unbound; auto. rewrite find_var_app in F. destruct (find_var d1 q); congruence.
  - intros z q Hq. apply res_unbound; auto. apply (vars_res_unbound _ _ _ W2 Hq).
  - intros z q Hq. apply res_unbound; auto. apply (vars_res_unbound _ _ _ Ws2 Hq).
  - exists y. split; auto. apply named_vars_touched; auto.
Qed.

(* ------------------------------------------------------------ a store made of layers *)

(* A store made from equations one at a time, passing over one the store
   so far refuses, as `store_of` does. *)
Definition step_store (f : list (var * bound) -> list (side * side) -> nat) d s (e : side * side) := match unify (f s [e]) d s [e] with Solved s' => s' | _ => s end.
Definition fold_store f d s eqs := fold_left (step_store f d) eqs s.
Fixpoint finishes (f : list (var * bound) -> list (side * side) -> nat) d s eqs : Prop :=
  match eqs with [] => True | e :: r => unify (f s [e]) d s [e] <> Spent /\ finishes f d (step_store f d s e) r end.
(* The same, None where a step was cut short. *)
Definition step_made (f : list (var * bound) -> list (side * side) -> nat) d (acc : option (list (var * bound))) (e : side * side) :=
  match acc with
  | None => None
  | Some s => match unify (f s [e]) d s [e] with Solved s' => Some s' | Clashes => Some s | Spent => None end
  end.
Definition fold_made f d s eqs := fold_left (step_made f d) eqs (Some s).

Lemma fold_made_none f d eqs : fold_left (step_made f d) eqs None = None.
Proof. induction eqs as [|e r IH]; simpl; auto. Qed.

(* A store made with no step cut short is the store made passing over
   each refused equation, every step finishing. *)
Lemma fold_made_some f d s eqs s' : fold_made f d s eqs = Some s' <-> finishes f d s eqs /\ s' = fold_store f d s eqs.
Proof.
  unfold fold_made, fold_store. revert s; induction eqs as [|e r IH]; intro s; simpl.
  - split; [intro Q; injection Q as <-; auto|intros [_ ->]; reflexivity].
  - unfold step_store. destruct (unify (f s [e]) d s [e]) as [a| |] eqn:U.
    + rewrite IH. split; [intros [F ->]; split; [split; [discriminate|exact F]|reflexivity]|intros [[_ F] ->]; auto].
    + rewrite IH. split; [intros [F ->]; split; [split; [discriminate|exact F]|reflexivity]|intros [[_ F] ->]; auto].
    + rewrite fold_made_none. split; [discriminate|intros [[N _] _]; congruence].
Qed.

Lemma step_store_ok f d s e : wf s -> wf (step_store f d s e) /\ (exists a, step_store f d s e = a ++ s) /\
  (forall th, models th s -> sat th [e] -> models th (step_store f d s e)).
Proof.
  intro W. unfold step_store. pose proof (unify_correct (f s [e]) d s [e] W) as C.
  destruct (unify (f s [e]) d s [e]) as [s'| |]; simpl in C.
  - destruct C as [W' [D M]]. split; [|split]; auto. intros th Ms E. apply M. auto.
  - split; [auto|split; [exists []; auto|auto]].
  - split; [auto|split; [exists []; auto|auto]].
Qed.

(* Made from equations that have a unifier, every step finishing, the
   store's unifiers are those of the equations, whatever their order. *)
Theorem fold_store_exact f d s eqs : wf s -> finishes f d s eqs -> (exists th, models th s /\ sat th eqs) ->
  wf (fold_store f d s eqs) /\ forall th, models th (fold_store f d s eqs) <-> models th s /\ sat th eqs.
Proof.
  revert s; induction eqs as [|e r IH]; intros s W Fin Con; simpl.
  - split; auto. intro th. split; [intro; split; auto; constructor|tauto].
  - destruct Fin as [N Fin]. unfold fold_store in IH.
    destruct Con as [th0 [M0 E0]]. apply Forall_cons_iff in E0 as [E0 R0].
    pose proof (unify_correct (f s [e]) d s [e] W) as C. unfold step_store in *.
    destruct (unify (f s [e]) d s [e]) as [s'| |] eqn:U; simpl in C; [|exfalso|congruence].
    + destruct C as [W' [_ M]]. destruct (IH s' W' Fin) as [Wf Mf].
      { exists th0. split; auto. apply M. split; auto. constructor; auto. }
      split; auto. intro th. rewrite Mf, M. unfold sat. rewrite !Forall_cons_iff, Forall_nil_iff. tauto.
    + apply (C th0); auto. constructor; auto.
Qed.

Corollary fold_store_order_free f1 f2 d1 d2 s e1 e2 :
  wf s -> (forall th, sat th e1 <-> sat th e2) -> (exists th, models th s /\ sat th e1) ->
  finishes f1 d1 s e1 -> finishes f2 d2 s e2 ->
  forall th, models th (fold_store f1 d1 s e1) <-> models th (fold_store f2 d2 s e2).
Proof.
  intros W E [th0 [M0 S0]] F1 F2 th.
  rewrite (proj2 (fold_store_exact f1 d1 s e1 W F1 (ex_intro _ th0 (conj M0 S0)))).
  rewrite (proj2 (fold_store_exact f2 d2 s e2 W F2 (ex_intro _ th0 (conj M0 (proj1 (E th0) S0))))).
  rewrite E. reflexivity.
Qed.
End Store.

(* ------------------------------------------------------------ the binder read pointwise *)

Section Binders.
Variable shape_of : nat -> shape.
Variables b1 b2 : runs -> nat -> runs.
Hypothesis same : forall p c, b1 p c = b2 p c.

Lemma walk_binders fuel s c : walk shape_of b1 fuel s c = walk shape_of b2 fuel s c.
Proof.
  revert c; induction fuel as [|n IH]; intro c; simpl; auto.
  destruct (find_var s c) as [[ctx w|c']|]; auto. destruct (shape_of w); auto. rewrite same. apply IH.
Qed.

Lemma resolve_binders s x : resolve shape_of b1 s x = resolve shape_of b2 s x.
Proof.
  destruct x as [c|ctx v]; unfold resolve; [apply walk_binders|]. destruct (shape_of v); auto. rewrite same. apply walk_binders.
Qed.

Lemma occurs_binders fuel s x y : occurs shape_of b1 fuel s x y = occurs shape_of b2 fuel s x y.
Proof.
  revert y; induction fuel as [|n IH]; intro y; simpl; auto. rewrite resolve_binders.
  destruct (resolve shape_of b2 s y) as [c|ctx v h args]; auto.
  induction args as [|a args IHa]; simpl; auto. rewrite IHa, IH. reflexivity.
Qed.

Lemma unify_binders fuel d s eqs : unify shape_of b1 fuel d s eqs = unify shape_of b2 fuel d s eqs.
Proof.
  revert s eqs; induction fuel as [|n IH]; intros s eqs; simpl; auto.
  destruct eqs as [|[a b] rest]; auto. rewrite !resolve_binders.
  destruct (resolve shape_of b2 s a), (resolve shape_of b2 s b);
    repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    rewrite ?occurs_binders; repeat match goal with |- context [occurs shape_of b2 n s ?x ?t] => destruct (occurs shape_of b2 n s x t) as [[|]|] end;
    auto.
Qed.
End Binders.

(* ------------------------------------------------------------ Machine.v's readings of the store *)

Section MachineStore.
Opaque unify.
Variable shape_of : nat -> shape.
Variable size : nat -> nat.
Hypothesis parts_smaller : forall v h a x, shape_of v = Rigid h a -> In x a -> size x < size v.

Local Abbreviation wf0 := (wf shape_of size nowhere).
Local Abbreviation models0 := (models shape_of size nowhere).
Local Abbreviation sat0 := (sat shape_of size nowhere).
Local Abbreviation res0 := (res shape_of size nowhere).
Local Abbreviation rs0 := (rs shape_of size nowhere).
Local Abbreviation dbound0 := (dbound shape_of size nowhere).

(* The equations the layers of [gs] hold, innermost first. *)
Definition layered (m : machine) (gs : list (list nat)) : list (side * side) :=
  map (fun e => equation (fst e) (snd e)) (flat_map (fun g => equations (layer_of m g)) gs).

Lemma fold_left_pointwise {A B} (f g : A -> B -> A) l c : (forall a b, f a b = g a b) -> fold_left f l c = fold_left g l c.
Proof. intro E. revert c; induction l as [|b l IH]; intro c; simpl; auto. rewrite E. apply IH. Qed.

Lemma fold_left_map' {A B C} (f : C -> B -> C) (g : A -> B) l c : fold_left f (map g l) c = fold_left (fun c a => f c (g a)) l c.
Proof. revert c; induction l as [|a l IH]; intro c; simpl; auto. Qed.

Lemma store_of_fold m gs : store_of shape_of m gs = fold_made shape_of nowhere (unify_fuel shape_of) (var_depth m) [] (layered m gs).
Proof.
  unfold fold_made, layered. rewrite fold_left_map'. unfold store_of.
  generalize (Some (@nil (var * bound))) as acc. induction gs as [|g gs IH]; intro acc; [reflexivity|].
  cbn [flat_map]. rewrite fold_left_app. cbn [fold_left]. rewrite <- IH. reflexivity.
Qed.

Lemma fold_store_wf f d s eqs : wf0 s -> wf0 (fold_store shape_of nowhere f d s eqs).
Proof.
  unfold fold_store. revert s; induction eqs as [|e r IH]; intros s W; simpl; auto.
  apply IH. apply (step_store_ok shape_of size parts_smaller nowhere f d s e W).
Qed.

(* What `store_of` makes, where nothing was cut short, is the store made
   from the layers' equations, every step finishing. *)
Lemma store_of_made m gs s : store_of shape_of m gs = Some s ->
  finishes shape_of nowhere (unify_fuel shape_of) (var_depth m) [] (layered m gs) /\ s = fold_store shape_of nowhere (unify_fuel shape_of) (var_depth m) [] (layered m gs).
Proof. rewrite store_of_fold. apply fold_made_some. Qed.

Lemma store_of_wf m gs s : store_of shape_of m gs = Some s -> wf0 s.
Proof. intro E. destruct (store_of_made m gs s E) as [_ ->]. apply fold_store_wf. constructor. Qed.

Lemma sat_members th e1 e2 : (forall e, In e e1 <-> In e e2) -> (sat0 th e1 <-> sat0 th e2).
Proof. intro E. unfold sat. rewrite !Forall_forall. split; intros H e He; apply H, E, He. Qed.

(* The store of layers that agree is the same in every order: its
   unifiers are those of the equations the layers hold, read as a set. *)
Theorem store_of_order_free m1 m2 gs1 gs2 s1 s2 :
  (forall e, In e (layered m1 gs1) <-> In e (layered m2 gs2)) -> (exists th, sat0 th (layered m1 gs1)) ->
  store_of shape_of m1 gs1 = Some s1 -> store_of shape_of m2 gs2 = Some s2 ->
  forall th, models0 th s1 <-> models0 th s2.
Proof.
  intros E [th0 S0] M1 M2. apply store_of_made in M1 as [F1 ->]. apply store_of_made in M2 as [F2 ->].
  apply fold_store_order_free; auto.
  - constructor.
  - intro th. apply sat_members. exact E.
  - exists th0. split; auto. constructor.
Qed.

(* And it only grows with the layers, while they agree. *)
Theorem store_of_grows m1 m2 gs1 gs2 s1 s2 :
  incl (layered m1 gs1) (layered m2 gs2) -> (exists th, sat0 th (layered m2 gs2)) ->
  store_of shape_of m1 gs1 = Some s1 -> store_of shape_of m2 gs2 = Some s2 ->
  forall th, models0 th s2 -> models0 th s1.
Proof.
  intros I [th0 S0] M1 M2 th M. apply store_of_made in M1 as [F1 ->]. apply store_of_made in M2 as [F2 ->].
  assert (S1 : sat0 th0 (layered m1 gs1)) by (apply (sat_incl shape_of size nowhere) with (e2 := layered m2 gs2); auto).
  apply (proj2 (fold_store_exact shape_of size parts_smaller nowhere _ _ _ _ (wf_nil _ _ _) F2 (ex_intro _ th0 (conj (Forall_nil _) S0)))) in M as [_ M].
  apply (proj2 (fold_store_exact shape_of size parts_smaller nowhere _ _ _ _ (wf_nil _ _ _) F1 (ex_intro _ th0 (conj (Forall_nil _) S1)))).
  split; [constructor|]. apply (sat_incl shape_of size nowhere) with (e2 := layered m2 gs2); auto.
Qed.

Lemma hole_head_is m g x : hole_head shape_of m g x =
  if negb (is_hole x) then None else
  match read_store shape_of m g x with Some s => head_of shape_of nowhere s (live x) | None => None end.
Proof. reflexivity. Qed.

(* `Final` of a hole: a head once had is kept as the store grows, and is
   the same whatever order made it. *)
Theorem hole_head_grows m1 g1 m2 g2 x h s1 s2 :
  read_store shape_of m1 g1 x = Some s1 -> read_store shape_of m2 g2 x = Some s2 ->
  (forall th, models0 th s2 -> models0 th s1) ->
  hole_head shape_of m1 g1 x = Some h -> hole_head shape_of m2 g2 x = Some h.
Proof.
  intros R1 R2. rewrite !hole_head_is, R1, R2. destruct (is_hole x); simpl; [|discriminate]. intro M.
  apply (head_grows shape_of size parts_smaller nowhere s1); auto; eapply store_of_wf; eassumption.
Qed.

Lemma added_is d s eqs : added shape_of d s eqs =
  match unify shape_of nowhere (unify_fuel shape_of s (map (fun e => equation (fst e) (snd e)) eqs)) d s (map (fun e => equation (fst e) (snd e)) eqs) with
  | Solved s' => Solved (added_to s s') | u => u end.
Proof. reflexivity. Qed.

(* `AtLeast` of a hole: entailed stays entailed as the store grows, and
   is the same whatever order made it. *)
Theorem hole_entails_grows m1 g1 m2 g2 x v s1 s2 :
  read_store shape_of m1 g1 x = Some s1 -> read_store shape_of m2 g2 x = Some s2 ->
  (forall th, models0 th s2 -> models0 th s1) ->
  unify shape_of nowhere (unify_fuel shape_of s2 [equation x v]) (var_depth m2) s2 [equation x v] <> Spent ->
  hole_entails shape_of m1 g1 x v = true -> hole_entails shape_of m2 g2 x v = true.
Proof.
  intros R1 R2 M N. unfold hole_entails, hole_needs. rewrite R1, R2, !added_is. cbn [map fst snd]. destruct (is_hole x); cbn [andb]; [|discriminate].
  destruct (unify shape_of nowhere (unify_fuel shape_of s1 [equation x v]) (var_depth m1) s1 [equation x v]) as [s1'| |] eqn:U1; try discriminate.
  destruct (added_to s1 s1') eqn:A; [|discriminate]. intros _.
  destruct (entailed_grows shape_of size parts_smaller nowhere (unify_fuel shape_of s1 [equation x v]) (unify_fuel shape_of s2 [equation x v]) (var_depth m1) (var_depth m2)
              s1 s2 [equation x v] s1' (store_of_wf _ _ _ R1) (store_of_wf _ _ _ R2) M U1 A N)
    as [s2' [U2 A2]].
  rewrite U2, A2. reflexivity.
Qed.

(* A script or a read refuted stays refuted as the store and the
   equations grow, and is refuted in every order. *)
Theorem added_clash_grows d1 d2 s1 s2 e1 e2 :
  wf0 s1 -> wf0 s2 -> (forall th, models0 th s2 -> models0 th s1) -> incl e1 e2 ->
  unify shape_of nowhere (unify_fuel shape_of s2 (map (fun e => equation (fst e) (snd e)) e2)) d2 s2 (map (fun e => equation (fst e) (snd e)) e2) <> Spent ->
  added shape_of d1 s1 e1 = Clashes -> added shape_of d2 s2 e2 = Clashes.
Proof.
  intros W1 W2 M I N. rewrite !added_is.
  pose proof (unify_grows shape_of size parts_smaller nowhere (unify_fuel shape_of s1 (map (fun e => equation (fst e) (snd e)) e1))
                (unify_fuel shape_of s2 (map (fun e => equation (fst e) (snd e)) e2)) d1 d2 s1 s2
                (map (fun e => equation (fst e) (snd e)) e1) (map (fun e => equation (fst e) (snd e)) e2) W1 W2 M) as G.
  destruct (unify shape_of nowhere (unify_fuel shape_of s1 (map (fun e => equation (fst e) (snd e)) e1)) d1 s1 (map (fun e => equation (fst e) (snd e)) e1)) as [a| |];
    try discriminate. intros _.
  assert (S : forall th, sat0 th (map (fun e => equation (fst e) (snd e)) e2) -> sat0 th (map (fun e => equation (fst e) (snd e)) e1)).
  { intro th. apply (sat_incl shape_of size nowhere). intros q Hq. apply in_map_iff in Hq as [e [Q He]]. subst q.
    apply in_map_iff. exists e. split; auto. }
  specialize (G S N). simpl in G. rewrite G. reflexivity.
Qed.

(* What `named` gives, where no walk was cut short: the holes of the
   bindings, by their names. *)
Lemma all_of_holes (S : list (var * bound)) (L : list (var * bound)) l : wf0 S ->
  all_of (map (fun e => option_map (fun hs => snd (fst e) :: map snd hs) (free_holes shape_of nowhere (walk_fuel shape_of S (side_of (snd e))) S (side_of (snd e)))) L) = Some l ->
  l = map snd (flat_map (fun e => fst e :: vars (rs0 S (dbound0 (snd e)))) L).
Proof.
  intros W. revert l. induction L as [|e L IH]; intros l A; cbn [map] in A.
  - cbn [all_of] in A. injection A as <-. reflexivity.
  - cbn [all_of] in A.
    destruct (free_holes shape_of nowhere (walk_fuel shape_of S (side_of (@snd (prod runs nat) bound e))) S (side_of (@snd (prod runs nat) bound e))) as [he|] eqn:F; cbn [option_map] in A; [|discriminate].
    destruct (all_of (map (fun e : runs * nat * bound => option_map (fun hs : list (runs * nat) => snd (fst e) :: map snd hs)
                                  (free_holes shape_of nowhere (walk_fuel shape_of S (side_of (snd e))) S (side_of (snd e)))) L)) as [lr|] eqn:R; [|discriminate].
    injection A as <-.
    rewrite (IH lr eq_refl). rewrite (free_holes_sound shape_of size parts_smaller nowhere S W _ _ he F).
    simpl. rewrite map_app. reflexivity.
Qed.

Lemma named_in s d ns n :
  wf0 (d ++ s) -> named shape_of s d = Some ns ->
  In n ns <-> exists y, In y (named_vars shape_of size nowhere s d) /\ snd y = n.
Proof.
  intros W E. unfold named in E.
  destruct (all_of _) as [l|] eqn:A; [|discriminate]. injection E as <-.
  rewrite (all_of_holes (d ++ s) d l W A). rewrite nodup_In, in_map_iff. unfold named_vars.
  split; intros [y [P Q]]; exists y; split; auto.
Qed.
Lemma added_to_app (d s : list (var * bound)) : added_to s (d ++ s) = d.
Proof. unfold added_to. rewrite length_app, Nat.add_sub, firstn_app, Nat.sub_diag, firstn_O, app_nil_r. apply firstn_all. Qed.

(* What a read of entailment waits on, where the store does not entail it:
   the holes its missing bindings name, the same in every order up to the
   classes of the store with the read's equation. *)
Theorem hole_waits_up_to_class d1 d2 s1 s2 x v s1' s2' ns1 ns2 n :
  wf0 s1 -> wf0 s2 -> (forall th, models0 th s1 <-> models0 th s2) ->
  unify shape_of nowhere (unify_fuel shape_of s1 [equation x v]) d1 s1 [equation x v] = Solved s1' ->
  unify shape_of nowhere (unify_fuel shape_of s2 [equation x v]) d2 s2 [equation x v] = Solved s2' ->
  named shape_of s1 (added_to s1 s1') = Some ns1 -> named shape_of s2 (added_to s2 s2') = Some ns2 ->
  In n ns1 -> exists y1 y2, snd y1 = n /\ In (snd y2) ns2 /\ res0 s2' y1 = res0 s2' y2.
Proof.
  intros W1 W2 M U1 U2 N1 N2 Hn.
  pose proof (unify_correct shape_of size parts_smaller nowhere (unify_fuel shape_of s1 [equation x v]) d1 s1 [equation x v] W1) as C1.
  pose proof (unify_correct shape_of size parts_smaller nowhere (unify_fuel shape_of s2 [equation x v]) d2 s2 [equation x v] W2) as C2.
  rewrite U1 in C1. rewrite U2 in C2. destruct C1 as [W1' [[a1 ->] M1]], C2 as [W2' [[a2 ->] M2]].
  rewrite added_to_app in *.
  apply (named_in s1 a1 ns1 n W1' N1) in Hn as [y1 [Hy1 <-]].
  destruct (named_up_to_class shape_of size parts_smaller nowhere s1 s2 a1 a2 y1 W1' W2' M) as [y2 [Hy2 E]]; auto.
  { intro th. rewrite M1, M2, M. reflexivity. }
  exists y1, y2. split; auto. split; auto. apply (named_in s2 a2 ns2 _ W2' N2). exists y2. auto.
Qed.

(* Whether layers and obligations have a unifier. *)
Definition agree_equations (gs : list group) (os : list owed) : list (side * side) :=
  map (fun e => equation (fst e) (snd e)) (flat_map (fun h => equations (layer h)) gs) ++
  flat_map (fun o => map (fun e => (Of_hole (binder_of os (owed_run o) (fst e), fst e), Of_value (owed_run o) (snd e))) (owed_eqs o)) os.

Lemma agree_is m gs os : agree shape_of m gs os =
  match unify shape_of (binder_of os) (unify_fuel shape_of [] (agree_equations gs os)) (var_depth m) [] (agree_equations gs os) with
  | Solved _ => Some true | Clashes => Some false | Spent => None end.
Proof. reflexivity. Qed.

Lemma existsb_members {A} (f : A -> bool) l1 l2 : (forall x, In x l1 <-> In x l2) -> existsb f l1 = existsb f l2.
Proof.
  intro E. destruct (existsb f l1) eqn:B1, (existsb f l2) eqn:B2; auto.
  - apply existsb_exists in B1 as [x [Hx Fx]]. rewrite <- B2. symmetry. apply existsb_exists. exists x. split; auto. apply E. auto.
  - apply existsb_exists in B2 as [x [Hx Fx]]. rewrite <- B1. apply existsb_exists. exists x. split; auto. apply E. auto.
Qed.

Lemma binder_of_permutation os1 os2 : Permutation os1 os2 -> forall p c, binder_of os1 p c = binder_of os2 p c.
Proof.
  intros P p c. unfold binder_of. generalize (length p) as n. revert p. intros p n. revert p.
  induction n as [|n IH]; intro p; simpl; auto. destruct p as [|e p]; auto.
  rewrite (existsb_members _ os1 os2) by (intro; split; apply Permutation_in; [|apply Permutation_sym]; auto).
  rewrite IH. reflexivity.
Qed.

Lemma agree_equations_permutation gs1 gs2 os1 os2 : Permutation gs1 gs2 -> Permutation os1 os2 ->
  forall e, In e (agree_equations gs1 os1) <-> In e (agree_equations gs2 os2).
Proof.
  intros Pg Po e. unfold agree_equations. rewrite !in_app_iff, !in_map_iff.
  assert (Ig : forall q, In q (flat_map (fun h => equations (layer h)) gs1) <-> In q (flat_map (fun h => equations (layer h)) gs2)).
  { intro q. rewrite !in_flat_map. split; intros [h [Hh Q]]; exists h; split; auto; [apply (Permutation_in h Pg)|apply (Permutation_in h (Permutation_sym Pg))]; auto. }
  assert (Same : forall o, map (fun e => (Of_hole (binder_of os1 (owed_run o) (fst e), fst e), Of_value (owed_run o) (snd e))) (owed_eqs o) =
                           map (fun e => (Of_hole (binder_of os2 (owed_run o) (fst e), fst e), Of_value (owed_run o) (snd e))) (owed_eqs o)).
  { intro o. apply map_ext. intro q. rewrite (binder_of_permutation os1 os2 Po). reflexivity. }
  rewrite !in_flat_map. split.
  - intros [[q [Q Hq]]|[o [Ho Q]]]; [left; exists q; split; auto; apply Ig; auto|right; exists o; split; [apply (Permutation_in o Po); auto|rewrite <- Same; auto]].
  - intros [[q [Q Hq]]|[o [Ho Q]]]; [left; exists q; split; auto; apply Ig; auto|right; exists o; split; [apply (Permutation_in o (Permutation_sym Po)); auto|rewrite Same; auto]].
Qed.

(* `agree` follows the equations of the layers and the obligations read
   as a set, each obligation's holes bound as its own. *)
Theorem agree_order_free m1 m2 gs1 gs2 os1 os2 :
  (forall p c, binder_of os1 p c = binder_of os2 p c) ->
  (forall e, In e (agree_equations gs1 os1) <-> In e (agree_equations gs2 os2)) ->
  unify shape_of (binder_of os1) (unify_fuel shape_of [] (agree_equations gs1 os1)) (var_depth m1) [] (agree_equations gs1 os1) <> Spent ->
  unify shape_of (binder_of os2) (unify_fuel shape_of [] (agree_equations gs2 os2)) (var_depth m2) [] (agree_equations gs2 os2) <> Spent ->
  agree shape_of m1 gs1 os1 = agree shape_of m2 gs2 os2.
Proof.
  intros B E N1 N2. rewrite !agree_is. rewrite <- (unify_binders shape_of _ _ B) in *.
  pose proof (unify_order_free shape_of size parts_smaller (binder_of os1) (unify_fuel shape_of [] (agree_equations gs1 os1))
                (unify_fuel shape_of [] (agree_equations gs2 os2)) (var_depth m1) (var_depth m2)
                [] [] (agree_equations gs1 os1) (agree_equations gs2 os2) (wf_nil _ _ _) (wf_nil _ _ _) (fun th => iff_refl _)) as O.
  assert (S : forall th, sat shape_of size (binder_of os1) th (agree_equations gs1 os1) <-> sat shape_of size (binder_of os1) th (agree_equations gs2 os2)).
  { intro th. unfold sat. rewrite !Forall_forall. split; intros H e He; apply H, E, He. }
  specialize (O S N1 N2).
  destruct (unify shape_of (binder_of os1) (unify_fuel shape_of [] (agree_equations gs1 os1)) (var_depth m1) [] (agree_equations gs1 os1)) as [| |],
           (unify shape_of (binder_of os1) (unify_fuel shape_of [] (agree_equations gs2 os2)) (var_depth m2) [] (agree_equations gs2 os2)) as [| |]; simpl in O; tauto.
Qed.

Corollary agree_permutation m1 m2 gs1 gs2 os1 os2 : Permutation gs1 gs2 -> Permutation os1 os2 ->
  unify shape_of (binder_of os1) (unify_fuel shape_of [] (agree_equations gs1 os1)) (var_depth m1) [] (agree_equations gs1 os1) <> Spent ->
  unify shape_of (binder_of os2) (unify_fuel shape_of [] (agree_equations gs2 os2)) (var_depth m2) [] (agree_equations gs2 os2) <> Spent ->
  agree shape_of m1 gs1 os1 = agree shape_of m2 gs2 os2.
Proof. intros Pg Po. apply agree_order_free; [apply binder_of_permutation|apply agree_equations_permutation]; auto. Qed.

(* A disagreement stays one as layers and obligations grow, where what
   was owed keeps the holes it binds as its own. *)
Theorem agree_grows m1 m2 gs1 gs2 os1 os2 :
  (forall p c, binder_of os1 p c = binder_of os2 p c) ->
  incl (agree_equations gs1 os1) (agree_equations gs2 os2) ->
  unify shape_of (binder_of os2) (unify_fuel shape_of [] (agree_equations gs2 os2)) (var_depth m2) [] (agree_equations gs2 os2) <> Spent ->
  agree shape_of m1 gs1 os1 = Some false -> agree shape_of m2 gs2 os2 = Some false.
Proof.
  intros B I N. rewrite !agree_is. rewrite <- (unify_binders shape_of _ _ B) in *.
  pose proof (unify_grows shape_of size parts_smaller (binder_of os1) (unify_fuel shape_of [] (agree_equations gs1 os1))
                (unify_fuel shape_of [] (agree_equations gs2 os2)) (var_depth m1) (var_depth m2)
                [] [] (agree_equations gs1 os1) (agree_equations gs2 os2) (wf_nil _ _ _) (wf_nil _ _ _) (fun th M => M)) as G.
  assert (S : forall th, sat shape_of size (binder_of os1) th (agree_equations gs2 os2) -> sat shape_of size (binder_of os1) th (agree_equations gs1 os1))
    by (intro th; apply sat_incl; exact I).
  specialize (G S N).
  destruct (unify shape_of (binder_of os1) (unify_fuel shape_of [] (agree_equations gs1 os1)) (var_depth m1) [] (agree_equations gs1 os1)) as [| |]; try discriminate. intros _.
  simpl in G. rewrite G. reflexivity.
Qed.
End MachineStore.

(* ------------------------------------------------------------ Machine.v's fuel is enough *)

(* Where a term is made after its parts, so that their codes are smaller,
   Machine.v's fuel finishes every unification and every walk: no store,
   read, tell, script or check of an obligation is ever cut short. *)
Section Fuel.
Transparent unify_fuel walk_fuel.
Variable shape_of : nat -> shape.
Hypothesis parts_below : forall v h a x, shape_of v = Rigid h a -> In x a -> x < v.
Variable binder : runs -> nat -> runs.
Let code := fun v : nat => v.
Let below : forall v h a x, shape_of v = Rigid h a -> In x a -> code x < code v := parts_below.

Lemma tsize_den ctx v : tsize (den shape_of code binder ctx v) = value_size shape_of v.
Proof.
  unfold den, value_size, code. generalize (S v) as f. intro f. revert v.
  induction f as [|f IH]; intro v; simpl; auto. destruct (shape_of v); simpl; auto.
  f_equal. rewrite map_map. f_equal. apply map_ext. intro; apply IH.
Qed.

Lemma tsize_side x : tsize (dside shape_of code binder x) = side_size shape_of x.
Proof. destruct x; simpl; auto. apply tsize_den. Qed.

Lemma in_list_max x l : In x l -> x <= list_max l.
Proof. intro H. pose proof (proj1 (list_max_le l (list_max l)) (le_n _)) as F. rewrite Forall_forall in F. auto. Qed.

Lemma widest_small s eqs : small shape_of code binder (widest shape_of s eqs) s eqs.
Proof.
  unfold widest. split.
  - intros x b H. unfold dbound. rewrite tsize_side.
    assert (side_size shape_of (side_of b) <= list_max (map (fun e => side_size shape_of (side_of (snd e))) s ++
              flat_map (fun e => [side_size shape_of (fst e); side_size shape_of (snd e)]) eqs)).
    { apply in_list_max. apply in_or_app. left. apply in_map_iff. exists (x, b). auto. }
    lia.
  - intros a b H. rewrite !tsize_side.
    assert (A : forall z, In z [side_size shape_of a; side_size shape_of b] ->
              z <= list_max (map (fun e => side_size shape_of (side_of (snd e))) s ++
                     flat_map (fun e => [side_size shape_of (fst e); side_size shape_of (snd e)]) eqs)).
    { intros z Hz. apply in_list_max. apply in_or_app. right. apply in_flat_map. exists (a, b). auto. }
    pose proof (A _ (or_introl eq_refl)). pose proof (A _ (or_intror (or_introl eq_refl))). lia.
Qed.

Theorem unify_fuel_enough depth s eqs : wf shape_of code binder s ->
  unify shape_of binder (unify_fuel shape_of s eqs) depth s eqs <> Spent.
Proof.
  intro W. pose proof (widest_small s eqs) as Sm.
  set (n := widest shape_of s eqs) in *. set (p := growth n s).
  assert (G : forall t, tsize (rs shape_of code binder s t) <= tsize t * p) by (intro; apply rs_size; exact (proj1 Sm)).
  assert (Wt := weight_bound shape_of code binder n p s eqs (proj2 Sm) G).
  pose proof (unsolved_weight shape_of code binder s eqs).
  apply (unify_steps shape_of code below binder depth n) with
    (k := length eqs * (2 * (n * p))) (w := length eqs * (2 * (n * p))) (p := p); auto; try lia.
  all: first [unfold n, widest; lia | unfold unify_fuel, enough_steps; fold n; fold p; lia].
Qed.

Theorem walk_fuel_enough s x : wf shape_of code binder s ->
  free_holes shape_of binder (walk_fuel shape_of s x) s x = Some (vars (rs shape_of code binder s (dside shape_of code binder x))).
Proof.
  intro W. apply (free_holes_spec shape_of code below binder s W).
  unfold walk_fuel, enough_walk.
  pose proof (widest_small s [(x, x)]) as [Sb Se]. set (n := widest shape_of s [(x, x)]) in *.
  pose proof (rs_size shape_of code binder n s (dside shape_of code binder x) Sb).
  destruct (Se x x (or_introl eq_refl)) as [Nx _].
  assert (tsize (dside shape_of code binder x) * growth n s <= n * growth n s) by (apply Nat.mul_le_mono_r; exact Nx). lia.
Qed.

(* So a store of layers is never cut short. *)
Lemma fold_made_finishes d s eqs : wf shape_of code binder s -> fold_made shape_of binder (unify_fuel shape_of) d s eqs <> None.
Proof.
  unfold fold_made. revert s; induction eqs as [|e r IH]; intros s W; simpl; [discriminate|].
  pose proof (unify_fuel_enough d s [e] W) as N.
  pose proof (unify_correct shape_of code below binder (unify_fuel shape_of s [e]) d s [e] W) as C.
  destruct (unify shape_of binder (unify_fuel shape_of s [e]) d s [e]) as [s'| |]; [|apply IH; exact W|congruence].
  destruct C as [W' _]. apply IH. exact W'.
Qed.
End Fuel.

Theorem store_of_finishes shape_of m gs :
  (forall v h a x, shape_of v = Rigid h a -> In x a -> x < v) -> store_of shape_of m gs <> None.
Proof.
  intro B. rewrite store_of_fold. apply (fold_made_finishes shape_of B nowhere). constructor.
Qed.

(* ------------------------------------------------------------ where the order shows *)

Section Examples.
Transparent unify_fuel walk_fuel.

(* Holes 1, 2 and 3; the values 101, 102 and 103 refer to them, and any
   other value is an atom. Every hole is made at one depth. *)
Definition example_shape (v : nat) : shape :=
  match v with 101 => Refers 1 | 102 => Refers 2 | 103 => Refers 3 | n => Rigid n [] end.
Definition one_depth : var -> nat := fun _ => 0.

(* Layers that disagree: `store_of` passes over the later of two
   equations, so the head a hole reads follows their order. *)
Example disagreeing_layers_follow_order :
  head_of example_shape nowhere (fold_store example_shape nowhere (fun _ _ => 64) one_depth [] [equation 1 10; equation 1 11]) (live 1) = Some 10 /\
  head_of example_shape nowhere (fold_store example_shape nowhere (fun _ _ => 64) one_depth [] [equation 1 11; equation 1 10]) (live 1) = Some 11.
Proof. cbv. auto. Qed.

(* The equations ?2 = ?3 and ?3 = ?2 in two orders bind ?2 or ?3; a read
   of ?1 = ?2 then names ?1 and ?3, or ?1 and ?2: one hole of the class
   {?2, ?3} each time, a different one. *)
Example waits_follow_order :
  let s1 := fold_store example_shape nowhere (fun _ _ => 64) one_depth [] [equation 2 103; equation 3 102] in
  let s2 := fold_store example_shape nowhere (fun _ _ => 64) one_depth [] [equation 3 102; equation 2 103] in
  match added example_shape one_depth s1 [(1, 102)], added example_shape one_depth s2 [(1, 102)] with
  | Solved d1, Solved d2 => named example_shape s1 d1 = Some [1; 3] /\ named example_shape s2 d2 = Some [1; 2]
  | _, _ => False
  end.
Proof. lazy. auto. Qed.
End Examples.
