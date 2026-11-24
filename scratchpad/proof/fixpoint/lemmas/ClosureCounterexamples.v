(* Why `reads_see_the_closure` (EngineStatements.v) asks a class of one
   number of parts per head and a walk that ends
   (`reads_see_the_closure_given`, necessary/Closure.v): without either
   it is false for every language that keeps its laws, on two states
   whose views hold the same classes.
   - Two numbers of parts. Root holds a hole [x] equal to [h()] and to
     [h(h())], told in either order. `heads_in` keeps a head once, with the
     number of parts of the first value of it the class lists, so
     `class_head` reads [h] with no part in one order and with one in the
     other.
   - A walk that meets its class again. Root holds [x = h(x)]; the second
     state holds the same equation in a group of its own too, which no
     view of Root reads. `value_settled` walks down with a fuel counted
     on the values of every group, so the second state settles [x] at a
     deeper value. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Engine EngineStatements EngineLayer1 fixpoint.lemmas.Classes fixpoint.lemmas.Covering necessary.Closure.
Import ListNotations.

Definition root_holding (es : list equality) := Group [] [] Root None [] es [] [] None [] [] [] [] [].
Definition holding (gs : list group) := State [] gs [] [] [] [] [] None Running.

Section Counterexamples.
Variable L : language.
Hypothesis Hl : laws L.

Let x := Described (Block 0) (Opened 0).
Let h := Head 0.
Let xv := of_hole L x.
Let told (a b : value) := Equality a b [] false.

Lemma head_eqb_same k : head_eqb k k = true.
Proof. destruct k; apply Nat.eqb_refl. Qed.

(* ------------------------------------------------------------ two numbers of parts *)

Let flat := rebuild L h [].
Let deep := rebuild L h [flat].
Definition two_arities_one := holding [root_holding [told xv flat; told xv deep]].
Definition two_arities_other := holding [root_holding [told xv deep; told xv flat]].

Lemma arity_values_apart : value_eqb flat xv = false /\ value_eqb deep xv = false /\ value_eqb xv flat = false /\
                           value_eqb xv deep = false /\ value_eqb flat deep = false /\ value_eqb deep flat = false.
Proof.
  destruct Hl as ((Hhole & Hrebuild & _) & _).
  assert (Sf : shape_of L flat = HeadOver h []) by apply Hrebuild.
  assert (Sd : shape_of L deep = HeadOver h [flat]) by apply Hrebuild.
  assert (Sx : shape_of L xv = IsHole x) by apply Hhole.
  repeat split; apply value_eqb_false; intros E; congruence.
Qed.

Lemma class_one : class_of two_arities_one [] xv = [flat; deep; xv].
Proof.
  destruct arity_values_apart as (A1 & A2 & A3 & A4 & A5 & A6).
  unfold class_of, class_in. cbn. rewrite !value_eqb_refl, A1, A2. cbn. rewrite !value_eqb_refl, A3, A4, A5, A6. reflexivity.
Qed.

Lemma class_other : class_of two_arities_other [] xv = [deep; flat; xv].
Proof.
  destruct arity_values_apart as (A1 & A2 & A3 & A4 & A5 & A6).
  unfold class_of, class_in. cbn. rewrite !value_eqb_refl, A1, A2. cbn. rewrite !value_eqb_refl, A3, A4, A5, A6. reflexivity.
Qed.

(* Two lists of the same equalities have the same classes. *)
Lemma classes_of_one_set (l1 l2 : list equality) v w :
  (forall e, In e l1 <-> In e l2) -> In w (class_in l1 v) <-> In w (class_in l2 v).
Proof.
  intros H. split; apply classes_grow; intros e He; apply in_class_in, H, He.
Qed.

Lemma two_arities_same_classes : forall v w, In w (class_of two_arities_one [] v) <-> In w (class_of two_arities_other [] v).
Proof.
  intros v w. unfold class_of.
  change (store_at two_arities_one []) with [told xv flat; told xv deep].
  change (store_at two_arities_other []) with [told xv deep; told xv flat].
  apply classes_of_one_set. intros e. cbn. tauto.
Qed.

Lemma two_arities_heads : class_head L two_arities_one [] x = Some (h, 0) /\ class_head L two_arities_other [] x = Some (h, 1).
Proof.
  destruct Hl as ((Hhole & Hrebuild & _) & _).
  assert (Sf : shape_of L flat = HeadOver h []) by apply Hrebuild.
  assert (Sd : shape_of L deep = HeadOver h [flat]) by apply Hrebuild.
  assert (Sx : shape_of L xv = IsHole x) by apply Hhole.
  unfold class_head, class_values. fold xv. rewrite class_one, class_other.
  unfold values_in. cbn. rewrite Sf, Sd, Sx. cbn. unfold the_head, heads_in. cbn. rewrite Sf, Sd. cbn.
  split; reflexivity.
Qed.

(* ------------------------------------------------------------ a walk that meets its class again *)

Let loop := rebuild L h [xv].
Definition a_loop := holding [root_holding [told xv loop]].
Definition a_loop_held_twice := holding [root_holding [told xv loop]; Group [1] [] Frame None [] [told xv loop] [] [] None [] [] [] [] []].

Lemma loop_store : store_at a_loop [] = store_at a_loop_held_twice [].
Proof. reflexivity. Qed.

Lemma loop_class s : store_at s [] = [told xv loop] -> class_of s [] xv = [loop; xv].
Proof.
  destruct Hl as ((Hhole & Hrebuild & _) & _).
  assert (Sl : shape_of L loop = HeadOver h [xv]) by apply Hrebuild.
  assert (Sx : shape_of L xv = IsHole x) by apply Hhole.
  assert (A1 : value_eqb loop xv = false) by (apply value_eqb_false; intros Q; congruence).
  assert (A2 : value_eqb xv loop = false) by (apply value_eqb_false; intros Q; congruence).
  intros E. unfold class_of, class_in. rewrite E. cbn. rewrite !value_eqb_refl, A1. cbn. rewrite !value_eqb_refl, A2. reflexivity.
Qed.

(* Each fuel more settles [x] one [h] deeper. *)
Lemma loop_settles s : store_at s [] = [told xv loop] ->
  settled_in L 0 s [] xv = loop /\ forall m, settled_in L (S m) s [] xv = rebuild L h [settled_in L m s [] xv].
Proof.
  intros E. pose proof Hl as ((Hhole & Hrebuild & _) & _).
  assert (Sl : shape_of L loop = HeadOver h [xv]) by apply Hrebuild.
  assert (Sx : shape_of L xv = IsHole x) by apply Hhole.
  assert (V : values_in L (class_of s [] xv) = [loop]) by (rewrite (loop_class s E); unfold values_in; cbn; rewrite Sl, Sx; reflexivity).
  assert (C : canonical L [loop] = Some loop) by (unfold canonical, the_head, heads_in; cbn; rewrite Sl; cbn; unfold has_head; rewrite Sl; reflexivity).
  assert (T : the_head L [loop] = Some (h, 1)) by (unfold the_head, heads_in; cbn; rewrite Sl; reflexivity).
  split.
  - cbn [settled_in]. rewrite V, C. reflexivity.
  - intros m. cbn [settled_in]. rewrite V, C, T, Sl. reflexivity.
Qed.

Lemma loop_deeper s : store_at s [] = [told xv loop] -> forall m, depth L (settled_in L m s [] xv) + 1 <= depth L (settled_in L (S m) s [] xv).
Proof.
  intros E m. pose proof Hl as ((_ & Hrebuild & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hdepth) & _).
  rewrite (proj2 (loop_settles s E) m).
  specialize (Hdepth _ h [settled_in L m s [] xv] (Hrebuild _ _) (settled_in L m s [] xv) (or_introl eq_refl)). lia.
Qed.

Lemma loop_apart s : store_at s [] = [told xv loop] -> forall m n, m < n -> settled_in L m s [] xv <> settled_in L n s [] xv.
Proof.
  intros E m n K. assert (D : forall k, depth L (settled_in L m s [] xv) + k <= depth L (settled_in L (m + k) s [] xv)).
  { induction k as [|k IH]; [rewrite !Nat.add_0_r; lia|]. pose proof (loop_deeper s E (m + k)). replace (m + S k) with (S (m + k)) by lia. lia. }
  intros Q. specialize (D (n - m)). replace (m + (n - m)) with n in D by lia. rewrite <- Q in D. lia.
Qed.

Lemma loop_universe : length (universe L a_loop [xv]) < length (universe L a_loop_held_twice [xv]).
Proof.
  unfold universe, store_values. cbn -[subterms]. rewrite !length_app. cbn -[subterms].
  assert (0 < length (subterms L xv)) by (unfold subterms; cbn; lia). lia.
Qed.

Theorem reads_see_the_closure_fails : ~ reads_see_the_closure L.
Proof.
  intros H.
  destruct (H two_arities_one two_arities_other [] x Hl two_arities_same_classes) as (Hh & _).
  destruct two_arities_heads as (H1 & H2). rewrite H1, H2 in Hh. discriminate.
Qed.

(* The walk alone fails it too: the class of [x] holds one head at one
   number of parts, the two views hold the same classes and read the same
   head, and [x] settles apart. *)
Theorem settling_a_loop_follows_the_fuel :
  (forall v w, In w (class_of a_loop [] v) <-> In w (class_of a_loop_held_twice [] v)) /\
  one_arity L (class_of a_loop [] xv) /\
  class_head L a_loop [] x = class_head L a_loop_held_twice [] x /\
  settled_value L a_loop [] x <> settled_value L a_loop_held_twice [] x.
Proof.
  pose proof Hl as ((Hhole & Hrebuild & _) & _).
  assert (Sl : shape_of L loop = HeadOver h [xv]) by apply Hrebuild.
  assert (Sx : shape_of L xv = IsHole x) by apply Hhole.
  assert (E1 : store_at a_loop [] = [told xv loop]) by reflexivity.
  assert (E2 : store_at a_loop_held_twice [] = [told xv loop]) by reflexivity.
  assert (Same : same_classes a_loop a_loop_held_twice []) by (intros v w; unfold class_of; rewrite loop_store; tauto).
  split; [exact Same|split; [|split]].
  - rewrite (loop_class _ E1). intros v w k ps qs [<-|[<-|[]]] [<-|[<-|[]]]; congruence.
  - unfold class_head, class_values, class_of. rewrite loop_store. reflexivity.
  - unfold settled_value, class_values. fold xv. rewrite (loop_class _ E1), (loop_class _ E2).
    unfold values_in. cbn [filter]. rewrite Sl. rewrite ?Sx, ?Hhole.
    change (value_settled L a_loop [] xv) with (settled_in L (S (length (universe L a_loop [xv]))) a_loop [] xv).
    change (value_settled L a_loop_held_twice [] xv) with (settled_in L (S (length (universe L a_loop_held_twice [xv]))) a_loop_held_twice [] xv).
    rewrite (settled_in_same L Hl _ a_loop a_loop_held_twice [] xv Same).
    intros Q. apply (loop_apart a_loop_held_twice E2 (S (length (universe L a_loop [xv]))) (S (length (universe L a_loop_held_twice [xv])))).
    + pose proof loop_universe. lia.
    + congruence.
Qed.

End Counterexamples.
