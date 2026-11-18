(* A block keeps to itself, over the design.

   The block of a place is the outermost question open there: the one the
   conductor asked for the block. A fact belongs to a block: an `Owned`
   fact by its block, a hole by the outermost question that made it. A
   tell stands only on a fact made inside the innermost frame
   (`made_inside`), and that is a fact of the block the tell runs in. So:

   - `blocks_keep_to_themselves`: a run whose questions open, and whose
     checks kept, all stand in blocks other than `c` changes no fact of
     block `c`. Woken checks run where they were kept, and a frame's
     choosing runs a check where it was kept, so this holds of everything
     a run does. It is what lets any order of blocks end alike (conduct/,
     `ends_alike`) with no condition on how rules are written.
   The block `c` is named by its code: the outermost question's key
   plus one (`code (outermost ..)`). *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore.
Import ListNotations.

(* Every place in play is outside block `c`. *)
Definition away (c : nat) (o : list (nat * option nat)) : Prop :=
  match outermost (map fst o) with Some b => S b <> c | None => False end.
Definition outside (c : nat) (s : state) : Prop :=
  away c (open s) /\ Forall (fun x => away c (at_open x)) (waiting s).

(* The facts of block `c`: an owned fact by its block, a hole by the
   outermost question that made it (a name has no block: it is never
   told). *)
Definition belongs (c : nat) (f : fact) : Prop :=
  match f with Owned b _ => S b = c | Made n => fst (Cantor.of_nat n) = S c end.
(* No fact of block `c` changed. *)
Definition same_cells (c : nat) (s s1 : state) : Prop :=
  forall f, belongs c f -> find (facts s1) (fact_code f) = find (facts s) (fact_code f).

Lemma fact_code_inj f g : fact_code f = fact_code g -> f = g.
Proof.
  destruct f as [b n|n], g as [b' n'|n']; simpl; intros E; try lia.
  - assert (X : Cantor.to_nat (b, n) = Cantor.to_nat (b', n')) by (apply (Nat.mul_cancel_l _ _ 2); [discriminate | exact E]).
    pose proof (Cantor.cancel_of_to (b, n)) as C1. pose proof (Cantor.cancel_of_to (b', n')) as C2.
    rewrite X in C1. rewrite C1 in C2. injection C2 as <- <-. reflexivity.
  - assert (n = n') by lia. congruence.
Qed.

Lemma outermost_cons k o : o <> [] -> outermost (k :: o) = outermost o.
Proof. destruct o; [congruence | reflexivity]. Qed.

Lemma away_push c k a o : away c o -> away c ((k, a) :: o).
Proof.
  unfold away. simpl. destruct o as [|[k' a'] o]; simpl; [tauto |].
  intros A. exact A.
Qed.

Lemma forall_remove_one (P : pending -> Prop) c l : Forall P l -> Forall P (remove_one c l).
Proof.
  induction 1 as [|x l Px Pl IH]; simpl; auto. destruct (same_check x c); auto.
Qed.

Lemma forall_filter (P : pending -> Prop) g l : Forall P l -> Forall P (filter g l).
Proof. induction 1 as [|x l Px _ IH]; simpl; auto. destruct (g x); auto. Qed.

Lemma forall_in (P : pending -> Prop) x l : Forall P l -> In x l -> P x.
Proof. rewrite Forall_forall. auto. Qed.

Lemma find_tell_other improve s k v s1 k' :
  tell_fact improve s k v = Some s1 -> k' <> k -> find (facts s1) k' = find (facts s) k'.
Proof.
  intros e N. unfold tell_fact in e.
  destruct (find (facts s) k) as [w|]; [destruct (improve k w v) as [u|]; [destruct (Nat.eqb u w)|]|];
    inversion e; subst; simpl; auto; apply Nat.eqb_neq in N; rewrite N; auto.
Qed.

(* A fact made inside the frame of a place outside block `c` is not of
   block `c`. *)
Lemma made_inside_away c s f : away c (open s) -> made_inside s f = true -> ~ belongs c f.
Proof.
  unfold away, made_inside, maker. intros A M B.
  destruct (outermost (map fst (open s))) as [b|]; [| contradiction]. simpl in M.
  destruct f as [m n|n]; simpl in B, M.
  - apply andb_prop in M as [M _]. apply andb_prop in M as [M _]. apply Nat.eqb_eq in M. simpl in M. congruence.
  - destruct (Cantor.of_nat n) as [k p]. apply andb_prop in M as [M _]. apply Nat.eqb_eq in M. simpl in M, B. congruence.
Qed.

(* A tell from outside block `c` changes no fact of `c`. *)
Lemma tell_keeps c s f v s1 improve cells_of :
  away c (open s) -> told improve cells_of s f v = Some s1 -> same_cells c s s1.
Proof.
  intros A T g B. pose proof (told_tell improve cells_of _ _ _ _ T) as e.
  unfold told in T. destruct (made_inside s f) eqn:M; [| discriminate].
  apply (find_tell_other improve s (fact_code f) v s1); auto.
  intros E. apply fact_code_inj in E. subst g. exact (made_inside_away c s f A M B).
Qed.

Lemma next_item_in declare l c : next_item declare l = Some c -> In c l.
Proof.
  induction l as [|x l IH]; simpl; [discriminate |].
  destruct (on x) as [f|].
  - intros H. right. apply IH, H.
  - destruct (next_item declare l) as [c'|] eqn:E; intros H.
    + destruct (before declare c' x); inversion H; subst; [right; apply IH; reflexivity | left; reflexivity].
    + inversion H; subst; left; reflexivity.
Qed.

Section Blocks.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
Variable c : nat.

Definition kept_in (s s1 : state) := outside c s -> outside c s1 /\ same_cells c s s1.

Lemma same_refl s : same_cells c s s.
Proof. intros n _. auto. Qed.

Lemma same_trans a b d : same_cells c a b -> same_cells c b d -> same_cells c a d.
Proof. intros X Y n B. rewrite Y, X; auto. Qed.

Lemma same_facts a b : facts a = facts b -> same_cells c a b.
Proof. intros E n _. rewrite E. auto. Qed.

Lemma kept_refl s : kept_in s s.
Proof. intros O. split; [exact O | apply same_refl]. Qed.

Lemma kept_trans a b d : kept_in a b -> kept_in b d -> kept_in a d.
Proof.
  intros X Y O. destruct (X O) as [O1 S1]. destruct (Y O1) as [O2 S2]. split; [exact O2 | eapply same_trans; eauto].
Qed.

(* A step that keeps the facts and the places outside. *)
Lemma kept_by s s1 : (outside c s -> outside c s1) -> facts s1 = facts s -> kept_in s s1.
Proof. intros F E O. split; [apply F, O | apply same_facts; symmetry; exact E]. Qed.

Lemma kept_place s p : kept_in s (with_place s p).
Proof. apply kept_by; [intros O; exact O | reflexivity]. Qed.

Lemma undo_same s s1 : grew s s1 -> same_cells c s (undo s s1).
Proof. intros G. apply same_facts. symmetry. apply grew_undo. exact G. Qed.

Lemma grew_closed s v q a o s1 :
  rounds improve final cells_of rule declare (viewed s v) q a o s1 -> grew s (closed s s1).
Proof. intros R. exact (grows_rounds improve final cells_of rule declare _ _ _ _ _ R). Qed.

Lemma outside_closed s s1 : outside c s -> outside c s1 -> outside c (closed s s1).
Proof. intros [A W] [A1 W1]. split; unfold closed; simpl; auto. Qed.

Lemma kept_undone s s1 : kept_in s s1 -> grew s s1 -> kept_in s (undo s s1).
Proof.
  intros K G O. destruct (K O) as [O1 S1]. split.
  - destruct O as [A W], O1 as [A1 W1]. split; unfold undo; simpl; auto.
  - apply undo_same. exact G.
Qed.

Ltac flat := repeat match goal with H : _ /\ _ |- _ => destruct H end.

Theorem blocks_keep_to_themselves :
  forall s p o s1, run improve final cells_of rule declare s p o s1 -> kept_in s s1.
Proof.
  apply (run_induction improve final cells_of rule declare
    (fun s p o s1 _ => kept_in s s1) (fun s p o s1 _ => kept_in s s1) (fun s o s1 _ => kept_in s s1)
    (fun s q o s1 _ => kept_in s s1) (fun s q a o s1 _ => kept_in s s1)
    (fun s q us a o s1 _ => kept_in s s1)
    (fun s cs o s1 _ => Forall (fun x => away c (at_open x)) cs -> kept_in s s1)).
  (* run *)
  - intros s r. apply kept_refl.
  - intros s q k r s1 o s2 Hn Ha IHa Hr IHr. exact (kept_trans _ _ _ IHa IHr).
  - intros s q k t s1 Hn Ha IHa. exact IHa.
  - intros s q k o s1 Hn Hr IHr. eapply kept_trans; [apply kept_place | exact IHr].
  - intros s f v k s1 s2 o s3 Ht Hw IHw Hk IHk Os.
    destruct (tell_frame improve _ _ _ _ (told_tell improve cells_of _ _ _ _ Ht)) as [[_ [_ [Fo _]]] [Fw _]].
    assert (Os1 : outside c s1) by (destruct Os as [A W]; split; [rewrite Fo | rewrite Fw]; auto).
    destruct (IHw (forall_filter _ _ _ (proj2 Os1)) Os1) as [Os2 S2]. destruct (IHk Os2) as [Os3 S3]. split; [exact Os3 |].
    eapply same_trans; [eapply tell_keeps; eauto; apply Os | eapply same_trans; eauto].
  - intros s f v k s1 t s2 Ht Hw IHw Os.
    destruct (tell_frame improve _ _ _ _ (told_tell improve cells_of _ _ _ _ Ht)) as [[_ [_ [Fo _]]] [Fw _]].
    assert (Os1 : outside c s1) by (destruct Os as [A W]; split; [rewrite Fo | rewrite Fw]; auto).
    destruct (IHw (forall_filter _ _ _ (proj2 Os1)) Os1) as [Os2 S2]. split; [exact Os2 |].
    eapply same_trans; [eapply tell_keeps; eauto; apply Os | exact S2].
  - intros s f v k Ht. apply kept_refl.
  - intros s q us a k s1 o s2 Hst Hc IHc Hk IHk. exact (kept_trans _ _ _ IHc IHk).
  - intros s q us a k t s1 Hst Hc IHc. exact IHc.
  - intros s q us a k o s1 Hlt Hr IHr. eapply kept_trans; [| exact IHr].
    apply kept_by; [intros [A W]; split; [exact A | simpl; constructor; auto] | reflexivity].
  - intros s p body k s0 r s1 o s2 He Hb IHb Hk IHk Os.
    destruct (enter_open _ _ _ He) as [Eo [Ef [_ [Ew _]]]].
    assert (O0 : outside c s0) by (destruct Os as [A W]; split; [rewrite Eo | rewrite Ew]; auto).
    destruct (IHb O0) as [O1 S1].
    assert (Or : outside c (restore s s1)) by (destruct Os, O1; split; unfold restore; simpl; auto).
    destruct (IHk Or) as [O2 S2]. split; [exact O2 |].
    eapply same_trans; [apply same_facts; symmetry; exact Ef |]. eapply same_trans; [exact S1 |].
    eapply same_trans; [apply same_facts; reflexivity | exact S2].
  - intros s p body k s0 t s1 He Hb IHb Os.
    destruct (enter_open _ _ _ He) as [Eo [Ef [_ [Ew _]]]].
    assert (O0 : outside c s0) by (destruct Os as [A W]; split; [rewrite Eo | rewrite Ew]; auto).
    destruct (IHb O0) as [O1 S1]. split; [destruct Os, O1; split; unfold restore; simpl; auto |].
    eapply same_trans; [apply same_facts; symmetry; exact Ef |]. exact S1.
  - intros s p body k o s2 He Hk IHk. exact IHk.
  - intros s body k v s1 s2 o s3 Ht IHt Hw IHw Hk IHk Os.
    destruct (IHt Os) as [Os1 S1].
    assert (Fc : Forall (fun x => away c (at_open x)) (committed declare s s1))
      by (unfold committed; destruct (staged declare s); [constructor | apply forall_filter; exact (proj2 Os)]).
    destruct (IHw Fc Os1) as [Os2 S2]. destruct (IHk Os2) as [Os3 S3]. split; [exact Os3 |].
    eapply same_trans; [exact S1 |]. eapply same_trans; eauto.
  - intros s body k v s1 t s2 Ht IHt Hw IHw Os.
    destruct (IHt Os) as [Os1 S1].
    assert (Fc : Forall (fun x => away c (at_open x)) (committed declare s s1))
      by (unfold committed; destruct (staged declare s); [constructor | apply forall_filter; exact (proj2 Os)]).
    destruct (IHw Fc Os1) as [Os2 S2]. split; [exact Os2 |]. eapply same_trans; eauto.
  - intros s body k d s1 o s2 Ht IHt Hk IHk Os.
    destruct (kept_undone _ _ IHt (grows_tried improve final cells_of rule declare _ _ _ _ Ht) Os) as [Ou Su].
    destruct (IHk Ou) as [O2 S2]. split; [exact O2 | eapply same_trans; eauto].
  - intros s body k a b p s1 o s2 Ht IHt Hk IHk Os.
    destruct (kept_undone _ _ IHt (grows_tried improve final cells_of rule declare _ _ _ _ Ht) Os) as [Ou Su].
    destruct (IHk Ou) as [O2 S2]. split; [exact O2 | eapply same_trans; eauto].
  - intros s body k t s1 Ht IHt Hn. exact (kept_undone _ _ IHt (grows_tried improve final cells_of rule declare _ _ _ _ Ht)).
  (* tried *)
  - intros s body o s1 Hst Hr IHr Hn. exact IHr.
  - intros s body d s1 Hst Hr IHr Hw. exact IHr.
  - intros s body d s1 f Hst Hr IHr Hw. exact IHr.
  - intros s body v s1 o s2 Hst Hr IHr Hl IHl Os.
    assert (Of : outside c (framed s)) by (destruct Os as [A W]; split; [exact A | constructor]).
    destruct (IHr Of) as [O1 S1]. destruct (IHl O1) as [O2 S2].
    assert (Or : outside c (rejoined s s2)) by (destruct Os, O2; split; unfold rejoined; simpl; auto).
    split; [exact Or |]. eapply same_trans; [apply same_facts; reflexivity |].
    eapply same_trans; [exact S1 | eapply same_trans; [exact S2 | apply same_facts; reflexivity]].
  - intros s body d s1 Hst Hr IHr Hw Os.
    assert (Of : outside c (framed s)) by (destruct Os as [A W]; split; [exact A | constructor]).
    destruct (IHr Of) as [O1 S1].
    assert (Or : outside c (rejoined s s1)) by (destruct Os, O1; split; unfold rejoined; simpl; auto).
    split; [exact Or |]. eapply same_trans; [apply same_facts; reflexivity |].
    eapply same_trans; [exact S1 | apply same_facts; reflexivity].
  - intros s body d s1 f Hst Hr IHr Hw Os.
    assert (Of : outside c (framed s)) by (destruct Os as [A W]; split; [exact A | constructor]).
    destruct (IHr Of) as [O1 S1].
    assert (Or : outside c (rejoined s s1)) by (destruct Os, O1; split; unfold rejoined; simpl; auto).
    split; [exact Or |]. eapply same_trans; [apply same_facts; reflexivity |].
    eapply same_trans; [exact S1 | apply same_facts; reflexivity].
  - intros s body t s1 Hst Hr IHr Os.
    assert (Of : outside c (framed s)) by (destruct Os as [A W]; split; [exact A | constructor]).
    destruct (IHr Of) as [O1 S1].
    assert (Or : outside c (rejoined s s1)) by (destruct Os, O1; split; unfold rejoined; simpl; auto).
    split; [exact Or |]. eapply same_trans; [apply same_facts; reflexivity |].
    eapply same_trans; [exact S1 | apply same_facts; reflexivity].
  (* labels *)
  - intros s Hw. apply kept_refl.
  - intros s f Hb. apply kept_refl.
  - intros s c0 s1 o s2 Hwo Hn Hc IHc Hl IHl Os.
    assert (Ac : away c (at_open c0)).
    { destruct Os as [A W]. apply (forall_in _ c0 (waiting s) W). apply (next_item_in _ _ _ Hn). }
    assert (Or : outside c (rescope s c0)) by (destruct Os as [A W]; split; unfold rescope; simpl; [exact Ac | apply forall_remove_one; exact W]).
    destruct (IHc Or) as [O1 S1].
    assert (Ob : outside c (back s s1)) by (destruct Os, O1; split; unfold back; simpl; auto).
    destruct (IHl Ob) as [O2 S2]. split; [exact O2 |].
    eapply same_trans; [apply same_facts; reflexivity |]. eapply same_trans; [exact S1 |].
    eapply same_trans; [apply same_facts; reflexivity | exact S2].
  - intros s c0 t s1 Hwo Hn Hc IHc Os.
    assert (Ac : away c (at_open c0)).
    { destruct Os as [A W]. apply (forall_in _ c0 (waiting s) W). apply (next_item_in _ _ _ Hn). }
    assert (Or : outside c (rescope s c0)) by (destruct Os as [A W]; split; unfold rescope; simpl; [exact Ac | apply forall_remove_one; exact W]).
    destruct (IHc Or) as [O1 S1]. split; [destruct Os, O1; split; unfold back; simpl; auto |].
    eapply same_trans; [apply same_facts; reflexivity |]. eapply same_trans; [exact S1 | apply same_facts; reflexivity].
  (* asked *)
  - intros s q o s1 e. destruct q; simpl in e; try discriminate; inversion e; subst; first [apply kept_refl | apply kept_place].
  - intros s q us v r s1 Hv Hf Hr IHr Hk Os.
    assert (Ov : outside c (viewed s v)) by (destruct Os; split; unfold viewed; simpl; auto).
    destruct (IHr Ov) as [O1 S1]. destruct (refused r).
    + exact (kept_undone _ _ (fun O => conj (outside_closed _ _ O O1) S1) (grew_closed _ _ _ _ _ _ Hr) Os).
    + split; [exact (outside_closed _ _ Os O1) | exact S1].
  - intros s q us v d s1 c0 Hv Hf Hr IHr Hk Os.
    assert (Ov : outside c (viewed s v)) by (destruct Os; split; unfold viewed; simpl; auto).
    destruct (IHr Ov) as [O1 S1].
    exact (kept_undone _ _ (fun O => conj (outside_closed _ _ O O1) S1) (grew_closed _ _ _ _ _ _ Hr) Os).
  - intros s q us v t s1 Hv Hf Hr IHr Os.
    assert (Ov : outside c (viewed s v)) by (destruct Os; split; unfold viewed; simpl; auto).
    destruct (IHr Ov) as [O1 S1].
    exact (kept_undone _ _ (fun O => conj (outside_closed _ _ O O1) S1) (grew_closed _ _ _ _ _ _ Hr) Os).
  - intros s q us v a Hv Hf. apply kept_place.
  - intros s q us v Hv Hf. apply kept_place.
  - intros s q us Hv. apply kept_place.
  (* rounds *)
  - intros s q a r s1 Hr IHr Hm Os.
    assert (Oo : outside c (opened (key_of q (scope s)) a s)) by (destruct Os; split; unfold opened; simpl; auto; apply away_push; auto).
    exact (IHr Oo).
  - intros s q x v s1 y o s2 Hr IHr Hj Hn Hk Hr2 IHr2. exact IHr2.
  - intros s q x v s1 y c0 Hr IHr Hj Hn Hk Os.
    assert (Oo : outside c (opened (key_of q (scope s)) (Some x) s)) by (destruct Os; split; unfold opened; simpl; auto; apply away_push; auto).
    exact (IHr Oo).
  - intros s q a t s1 Hr IHr Os.
    assert (Oo : outside c (opened (key_of q (scope s)) a s)) by (destruct Os; split; unfold opened; simpl; auto; apply away_push; auto).
    exact (IHr Oo).
  (* checked *)
  - intros s q us a r s1 Ha IHa Hg. exact IHa.
  - intros s q us a r s1 Ha IHa Hg. exact IHa.
  - intros s q us a f s1 Ha IHa. apply kept_by; [intros [A W]; split; [exact A | simpl; constructor; auto] | reflexivity].
  - intros s q us a t s1 Ha IHa Hn. exact IHa.
  (* wake *)
  - intros s HF. apply kept_refl.
  - intros s c0 cs o s1 Hg Hw IHw HF. exact (IHw (Forall_inv_tail HF)).
  - intros s c0 cs o s1 Hi Hs Hw IHw HF. eapply kept_trans; [| exact (IHw (Forall_inv_tail HF))].
    apply kept_by; [intros [A W]; split; [exact A | simpl; constructor; [exact (Forall_inv HF) | apply forall_remove_one; exact W]] | reflexivity].
  - intros s c0 cs s1 o s2 Hi Hs Hc IHc Hw IHw HF Os.
    assert (Or : outside c (rescope s c0)) by (destruct Os as [A W]; split; unfold rescope; simpl; [exact (Forall_inv HF) | apply forall_remove_one; exact W]).
    destruct (IHc Or) as [O1 S1].
    assert (Ob : outside c (back s s1)) by (destruct Os, O1; split; unfold back; simpl; auto).
    destruct (IHw (Forall_inv_tail HF) Ob) as [O2 S2]. split; [exact O2 |].
    eapply same_trans; [apply same_facts; reflexivity |]. eapply same_trans; [exact S1 |].
    eapply same_trans; [apply same_facts; reflexivity | exact S2].
  - intros s c0 cs t s1 Hi Hs Hc IHc HF Os.
    assert (Or : outside c (rescope s c0)) by (destruct Os as [A W]; split; unfold rescope; simpl; [exact (Forall_inv HF) | apply forall_remove_one; exact W]).
    destruct (IHc Or) as [O1 S1]. split; [destruct Os, O1; split; unfold back; simpl; auto |].
    eapply same_trans; [apply same_facts; reflexivity |]. eapply same_trans; [exact S1 | apply same_facts; reflexivity].
Qed.

End Blocks.
