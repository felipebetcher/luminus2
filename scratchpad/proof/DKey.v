(* The key over the design: a question does not know where it stands.

   - `key_of_injective`: two questions with one key are one kind and form
     with one view: the key says everything the rule is given of the
     scope, and nothing of where its variables stand.
   - `asked_twice_names_alike_holes_apart`: a name is one per question
     key and step, in any block; a hole is named by its block and its
     place inside it, so asks at different places share no hole.
   - `path_of_code_code`: a place is read back from its code.
   - `found_wherever_it_stands`: two asks of one question, from stores
     that differ only in the asker's scope, where the variables each
     names make the same view, give the same outcome and leave the same
     store; only the asker's scope, given back, differs. So an answer
     found under a key is the answer wherever the question stands, at
     whatever levels its variables are. The stores stand at one place,
     which conflicts and cells name.
   Cost: forming the view reads the binding of each variable the question
   uses, once (`view_of`), which is what `key_reads_every_used_variable`
   (DCost.v) says any sound key must read. *)
From Stdlib Require Import List Arith Lia.
From Stdlib Require Cantor.
From Proof Require Import Design.
Import ListNotations.

Lemma to_nat_injective a b c d : Cantor.to_nat (a, b) = Cantor.to_nat (c, d) -> a = c /\ b = d.
Proof.
  intros E. apply (f_equal Cantor.of_nat) in E. rewrite !Cantor.cancel_of_to in E. inversion E. auto.
Qed.

Lemma path_code_injective p p' : path_code p = path_code p' -> p = p'.
Proof.
  revert p'. induction p as [|q p IH]; intros [|q' p']; simpl; intros E; try discriminate; auto.
  injection E as E. apply to_nat_injective in E. destruct E as [Q P]. subst. f_equal. auto.
Qed.

Lemma code_injective a b : code a = code b -> a = b.
Proof. destruct a, b; simpl; intros E; congruence. Qed.

Lemma binding_code_injective b b' : binding_code b = binding_code b' -> b = b'.
Proof.
  destruct b as [t v k], b' as [t' v' k']. unfold binding_code. simpl. intros E.
  apply to_nat_injective in E. destruct E as [T E]. apply to_nat_injective in E. destruct E as [V K].
  apply code_injective in V. apply code_injective in K. subst. reflexivity.
Qed.

Lemma map_injective {A B} (f : A -> B) l m : (forall a b, f a = f b -> a = b) -> map f l = map f m -> l = m.
Proof.
  intros I. revert m. induction l as [|a l IH]; intros [|b m]; simpl; intros E; try discriminate; auto.
  injection E as E1 E2. f_equal; auto.
Qed.

Theorem key_of_injective q v q' v' : key_of q v = key_of q' v' -> q = q' /\ v = v'.
Proof.
  unfold key_of. intros E. apply to_nat_injective in E. destruct E as [Q P]. split; auto.
  apply path_code_injective in P. apply (map_injective binding_code); auto. apply binding_code_injective.
Qed.

(* A name is one per question key and step, in any block: two asks of one
   question make the same name at each step of its rule, wherever they
   stand. A hole is named by its block and its place inside the block, so
   two asks of one question at different places inside a block share no
   hole. *)
Theorem asked_twice_names_alike_holes_apart keys keys' place place' :
  (hd_error keys = hd_error keys' -> here place = here place' ->
     cell_name Name keys place = cell_name Name keys' place') /\
  (outermost keys = outermost keys' -> block_place place <> block_place place' ->
     cell_name Hole keys place <> cell_name Hole keys' place').
Proof.
  split.
  - intros K H. unfold cell_name. rewrite K, H. reflexivity.
  - intros O B. unfold cell_name. rewrite O. intros E.
    apply to_nat_injective in E. destruct E as [_ E]. apply path_code_injective in E. contradiction.
Qed.

(* `path_code` is read back by `path_of_code`: each step takes at least
   one off the number, so the number is enough fuel. *)
Lemma path_of_path_code p fuel : path_code p <= fuel -> path_of fuel (path_code p) = p.
Proof.
  revert fuel. induction p as [|q p IH]; intros fuel F.
  - destruct fuel; reflexivity.
  - pose proof (Cantor.to_nat_non_decreasing q (path_code p)) as D.
    pose proof (Cantor.cancel_of_to (q, path_code p)) as E.
    cbn [path_code] in F |- *. destruct fuel as [|fuel]; [lia |].
    cbn [path_of]. rewrite E. f_equal. apply IH. lia.
Qed.

Theorem path_of_code_code p : path_of_code (path_code p) = p.
Proof. unfold path_of_code. apply path_of_path_code. lia. Qed.

Section Found.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

(* Two stores that differ at most in the asker's scope. *)
Definition elsewhere (s t : state) :=
  facts s = facts t /\ place s = place t /\ forces s = forces t /\ open s = open t /\ waiting s = waiting t /\ mark s = mark t.

Lemma viewed_elsewhere s t v : elsewhere s t -> viewed s v = viewed t v.
Proof. intros [F [C [X [O [W M]]]]]. unfold viewed. rewrite F, C, X, O, W, M. reflexivity. Qed.

Theorem found_wherever_it_stands s t q us us' o s1 :
  elsewhere s t -> view_of (scope s) us = view_of (scope t) us' ->
  asked improve final cells_of rule declare s (Ruled q us) o s1 ->
  exists t1, asked improve final cells_of rule declare t (Ruled q us') o t1 /\ elsewhere s1 t1 /\
             scope s1 = scope s /\ scope t1 = scope t.
Proof.
  intros El Vw H. pose proof El as [F [C [X [O [W M]]]]].
  inversion H; subst.
  - match goal with e : reading _ _ _ _ = _ |- _ => simpl in e; discriminate end.
  - match goal with V : view_of _ us = Some ?v, R : rounds _ _ _ _ _ (viewed s ?v) _ _ _ _ |- _ =>
      rewrite (viewed_elsewhere s t v El) in R; rewrite Vw in V end.
    eexists. split; [eapply asked_ruled; eauto; [rewrite <- O; eauto | intros Rr; rewrite <- C, <- O; auto] |].
    destruct (refused r); unfold elsewhere, undo, closed; simpl; repeat split; congruence.
  - match goal with V : view_of _ us = Some ?v, R : rounds _ _ _ _ _ (viewed s ?v) _ _ _ _ |- _ =>
      rewrite (viewed_elsewhere s t v El) in R; rewrite Vw in V end.
    eexists. split; [eapply asked_ruled_unsettled; eauto; [rewrite <- O; eauto | rewrite <- C, <- O; eauto] |].
    unfold elsewhere, undo, closed; simpl; repeat split; congruence.
  - match goal with V : view_of _ us = Some ?v, R : rounds _ _ _ _ _ (viewed s ?v) _ _ _ _ |- _ =>
      rewrite (viewed_elsewhere s t v El) in R; rewrite Vw in V end.
    eexists. split; [eapply asked_ruled_stops; eauto; rewrite <- O; eauto |].
    unfold elsewhere, undo, closed; simpl; repeat split; congruence.
  - match goal with V : view_of _ us = Some _ |- _ => rewrite Vw in V end.
    eexists. split; [eapply asked_cycle; eauto; rewrite <- O; eauto | unfold elsewhere, with_place; simpl; repeat split; congruence].
  - match goal with V : view_of _ us = Some _ |- _ => rewrite Vw in V end.
    eexists. split; [eapply asked_cycle_refused; eauto; rewrite <- O; eauto | unfold elsewhere, with_place; simpl; repeat split; congruence].
  - match goal with V : view_of _ us = None |- _ => rewrite Vw in V end.
    eexists. split; [apply asked_no_view; auto | unfold elsewhere, with_place; simpl; repeat split; congruence].
Qed.

End Found.
