(* `reads_see_the_closure` (EngineStatements.v), proved.

   A read takes from a class only what its values are as a set: which
   heads, each with its number of parts, they have (`heads_in`), and the
   least by an order that is strict and total (`least_by`). So
   `class_head` reads the set alone, and `settled_in`, at one fuel and
   with one list of classes above, reads the classes alone.

   The fuel never ends the walk. A walk goes down into a class only where
   no class above it is that class, so the values above it are apart, and
   each lies in a list closed under the parts of the values of its class:
   the universe of the state. So a walk is never deeper than that list is
   long, and any fuel past it gives the same answer. Two states with the
   same classes are compared through the shorter of their two universes,
   which is closed under the parts of the classes of both. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Proof Require Import Engine EngineStatements EngineLayer1 fixpoint.lemmas.Classes necessary.Waits.
Import ListNotations.

(* ------------------------------------------------------------ the least by a strict total order *)

Section Least.
Variable A : Type.
Variable lt : A -> A -> bool.
Hypothesis order : strict_total lt.

Lemma least_by_fold (l : list A) (lo : A) :
  let r := fold_left (fun lo u => if lt u lo then u else lo) l lo in
  (r = lo \/ In r l) /\ lt lo r = false /\ forall u, In u l -> lt u r = false.
Proof.
  destruct order as (Hirr & Htr & _).
  revert lo. induction l as [|v l IH]; intros lo; cbn.
  - split; [now left|]. split; [apply Hirr|intros u []].
  - destruct (lt v lo) eqn:E.
    + destruct (IH v) as (Hin & Hv & Hall). split; [|split].
      * destruct Hin as [->|Hin]; right; [now left|now right].
      * destruct (lt lo (fold_left _ l v)) eqn:F; [|reflexivity].
        assert (lt v (fold_left (fun lo u => if lt u lo then u else lo) l v) = true) by (exact (Htr _ _ _ E F)). congruence.
      * intros u [<-|Hu]; [exact Hv|exact (Hall u Hu)].
    + destruct (IH lo) as (Hin & Hlo & Hall). split; [|split].
      * destruct Hin as [->|Hin]; [now left|right; now right].
      * exact Hlo.
      * intros u [->|Hu]; [|exact (Hall u Hu)].
        destruct Hin as [Hr|Hin].
        -- rewrite Hr. exact E.
        -- destruct (lt u (fold_left _ l lo)) eqn:F; [|reflexivity].
           exfalso. destruct (lt lo u) eqn:G.
           ++ assert (lt lo (fold_left (fun lo u => if lt u lo then u else lo) l lo) = true) by (exact (Htr _ _ _ G F)). congruence.
           ++ destruct order as (_ & _ & Htot). rewrite (Htot u lo E G) in F. congruence.
Qed.

(* The least of a list: in it, and nothing of it below. *)
Lemma least_by_spec (l : list A) m : least_by lt l = Some m -> In m l /\ forall u, In u l -> lt u m = false.
Proof.
  destruct l as [|x rest]; [discriminate|]. intros H. injection H as <-.
  destruct (least_by_fold rest x) as (Hin & Hx & Hall). split.
  - destruct Hin as [->|Hin]; [now left|now right].
  - intros u [<-|Hu]; [exact Hx|exact (Hall u Hu)].
Qed.

(* So it is the least of the set. *)
Lemma least_by_same (l1 l2 : list A) : (forall v, In v l1 <-> In v l2) -> least_by lt l1 = least_by lt l2.
Proof.
  intros H. destruct (least_by lt l1) as [m1|] eqn:E1, (least_by lt l2) as [m2|] eqn:E2.
  - apply least_by_spec in E1 as (H1 & A1). apply least_by_spec in E2 as (H2 & A2).
    destruct order as (_ & _ & Htot). f_equal. apply Htot; [apply A2, H, H1|apply A1, H, H2].
  - destruct l1 as [|x l1]; [discriminate|]. destruct l2 as [|y l2]; [|discriminate].
    exfalso. apply (proj1 (H x)). now left.
  - destruct l2 as [|y l2]; [discriminate|]. destruct l1 as [|x l1]; [|discriminate].
    exfalso. apply (proj2 (H y)). now left.
  - reflexivity.
Qed.
End Least.

(* ------------------------------------------------------------ what a class gives a read *)

Section Reads.
Variable L : language.
Hypothesis Hl : laws L.

Definition same_values (vs ws : list value) : Prop := forall v, In v vs <-> In v ws.

Lemma the_head_one vs e : the_head L vs = Some e -> heads_in L vs = [e].
Proof. unfold the_head. destruct (heads_in L vs) as [|e1 [|e' rest]]; try discriminate. now intros [= ->]. Qed.

(* The one head of a list, if any, is a property of its values as a set. *)
Lemma the_head_same vs ws : same_values vs ws -> the_head L vs = the_head L ws.
Proof.
  intros H. destruct (the_head L vs) as [e|] eqn:E.
  - apply the_head_one in E. destruct (the_head L ws) as [e'|] eqn:F.
    + apply the_head_one in F. assert (In e (heads_in L ws)) as K by (apply (heads_in_same L vs ws H); rewrite E; now left).
      rewrite F in K. now destruct K as [->|[]].
    + exfalso. assert (the_head L vs = None) by (apply (the_head_none_same L ws vs); [intros v; symmetry; apply H|exact F]).
      unfold the_head in H0. rewrite E in H0. discriminate.
  - symmetry. exact (the_head_none_same L vs ws H E).
Qed.

Lemma filter_same (f : value -> bool) vs ws : same_values vs ws -> same_values (filter f vs) (filter f ws).
Proof. intros H v. rewrite !filter_In, (H v). tauto. Qed.

(* The canonical member reads the set alone. *)
Lemma canonical_same vs ws : same_values vs ws -> canonical L vs = canonical L ws.
Proof.
  intros H. pose proof Hl as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hord & _) & _).
  unfold canonical. rewrite (the_head_same vs ws H). destruct (the_head L ws) as [[h n]|].
  - apply least_by_same; [exact Hord|]. now apply filter_same.
  - now apply least_by_same.
Qed.

(* The canonical member is a value of the list. *)
Lemma canonical_in vs c : canonical L vs = Some c -> In c vs.
Proof.
  pose proof Hl as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hord & _) & _).
  unfold canonical. destruct (the_head L vs) as [[h n]|]; intros K; apply least_by_spec in K as (K & _); try exact Hord.
  - apply filter_In in K. apply K.
  - exact K.
Qed.

(* ------------------------------------------------------------ settling at one fuel *)

(* The classes of two states, as sets, in [g]'s view. *)
Definition same_classes (s1 s2 : state) g : Prop := forall v w, In w (class_of s1 g v) <-> In w (class_of s2 g v).

Lemma has_same (vs ws : list value) u : same_values vs ws -> existsb (value_eqb u) vs = existsb (value_eqb u) ws.
Proof.
  intros H. destruct (existsb (value_eqb u) vs) eqn:E1, (existsb (value_eqb u) ws) eqn:E2; try reflexivity; exfalso.
  - apply existsb_exists in E1 as (w & Hw & Ew). apply value_eqb_true in Ew as ->.
    assert (existsb (value_eqb w) ws = true) by (apply existsb_exists; exists w; split; [apply H, Hw|apply value_eqb_refl]). congruence.
  - apply existsb_exists in E2 as (w & Hw & Ew). apply value_eqb_true in Ew as ->.
    assert (existsb (value_eqb w) vs = true) by (apply existsb_exists; exists w; split; [apply H, Hw|apply value_eqb_refl]). congruence.
Qed.

Lemma settled_in_same n s1 s2 g above v : same_classes s1 s2 g -> settled_in L n s1 g above v = settled_in L n s2 g above v.
Proof.
  intros H. pose proof Hl as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hord & _) & _).
  revert above v. induction n as [|n IH]; intros above v; cbn [settled_in].
  - assert (Hv : same_values (values_in L (class_of s1 g v)) (values_in L (class_of s2 g v))) by (apply filter_same; intros w; apply H).
    rewrite (canonical_same _ _ Hv). destruct (canonical L _); [reflexivity|].
    rewrite (least_by_same value (value_before L) Hord _ _ (H v)). reflexivity.
  - assert (Hv : same_values (values_in L (class_of s1 g v)) (values_in L (class_of s2 g v))) by (apply filter_same; intros w; apply H).
    rewrite (canonical_same _ _ Hv), (the_head_same _ _ Hv). destruct (canonical L _) as [c|].
    + destruct (the_head L _) as [[h k]|]; [|reflexivity].
      destruct (shape_of L c); try reflexivity.
      assert (Ab : existsb (fun u => existsb (value_eqb u) (class_of s1 g v)) above = existsb (fun u => existsb (value_eqb u) (class_of s2 g v)) above).
      { clear IH. induction above as [|u rest IHa]; [reflexivity|]. change (existsb (value_eqb u) (class_of s1 g v) || existsb (fun u => existsb (value_eqb u) (class_of s1 g v)) rest = existsb (value_eqb u) (class_of s2 g v) || existsb (fun u => existsb (value_eqb u) (class_of s2 g v)) rest). rewrite (has_same _ _ u (H v)), IHa. reflexivity. }
      rewrite Ab.
      destruct (existsb (fun u => existsb (value_eqb u) (class_of s2 g v)) above); [reflexivity|]. f_equal. apply map_ext. intros p. apply IH.
    + rewrite (least_by_same value (value_before L) Hord _ _ (H v)). reflexivity.
Qed.

(* [w] lies just below [v] in [g]'s view: a part of a value of its class. *)
Definition below (s : state) g (w v : value) : Prop := exists u, In u (class_of s g v) /\ In w (parts_of L u).

(* ------------------------------------------------------------ the walk stays in the universe *)

Lemma below_values_has n v : In v (below_values L n v).
Proof. destruct n; now left. Qed.

(* A value below one of [below_values n a] is in it, where [n] passes [a]'s depth. *)
Lemma below_values_closed n a : depth L a < n ->
  forall w, In w (below_values L n a) -> forall p, In p (parts_of L w) -> In p (below_values L n a).
Proof.
  pose proof Hl as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hdepth & _) & _).
  revert a. induction n as [|n IH]; intros a Ha w Hw p Hp; [lia|].
  cbn in Hw |- *. destruct (shape_of L a) as [|h ps| |] eqn:Sa.
  - destruct Hw as [<-|[]]. unfold parts_of in Hp. now rewrite Sa in Hp.
  - right. destruct Hw as [<-|Hw].
    + unfold parts_of in Hp. rewrite Sa in Hp. apply in_flat_map. exists p. split; [exact Hp|apply below_values_has].
    + apply in_flat_map in Hw as (q & Hq & Hw). apply in_flat_map. exists q. split; [exact Hq|].
      assert (Dq : depth L q < n) by (specialize (Hdepth a h ps Sa q Hq); lia). exact (IH q Dq w Hw p Hp).
  - destruct Hw as [<-|[]]. unfold parts_of in Hp. now rewrite Sa in Hp.
  - destruct Hw as [<-|[]]. unfold parts_of in Hp. now rewrite Sa in Hp.
Qed.

Lemma universe_closed s vs w p : In w (universe L s vs) -> In p (parts_of L w) -> In p (universe L s vs).
Proof.
  unfold universe. intros Hw Hp. apply in_flat_map in Hw as (a & Ha & Hw). apply in_flat_map. exists a. split; [exact Ha|].
  exact (below_values_closed (S (depth L a)) a ltac:(lia) w Hw p Hp).
Qed.

Lemma universe_has s vs v : In v vs -> In v (universe L s vs).
Proof. intros H. apply in_flat_map. exists v. split; [apply in_or_app; now left|apply below_values_has]. Qed.

(* A value of a class is the value itself, or a side of an equality of the view. *)
Lemma class_member s g v u : In u (class_of s g v) -> u = v \/ In u (store_values s).
Proof.
  unfold class_of. rewrite class_iff. intros K. induction K as [a b E|a|a b c _ IH1 _ IH2].
  - right. destruct E as [E|E]; apply in_map_iff in E as (e & Ee & He); injection Ee as Ea Eb;
      unfold store_at in He; apply in_flat_map in He as (y & _ & He); unfold layer_equations in He;
      destruct (find_group s y) as [h|] eqn:F; try contradiction;
      apply find_some in F as (F & _); unfold store_values; apply in_flat_map; exists h; split; try exact F;
      apply in_flat_map; exists e; split; try exact He; [right; left|left]; congruence.
  - now left.
  - destruct IH2 as [->|IH2]; [exact IH1|now right].
Qed.

Lemma below_in_universe s g vs w x : In w (universe L s vs) -> below s g x w -> In x (universe L s vs).
Proof.
  intros Hw (u & Hu & Hx). destruct (class_member s g w u Hu) as [->|Hu'].
  - exact (universe_closed s vs w x Hw Hx).
  - apply (universe_closed s vs u); [|exact Hx]. apply in_flat_map. exists u. split; [apply in_or_app; now right|apply below_values_has].
Qed.

(* ------------------------------------------------------------ the fuel never ends a walk *)

(* Past the length of a list closed under what lies below, the fuel
   changes nothing: the values above a walk are apart and in the list. *)
Lemma settled_in_fuel s g (U : list value) : (forall w x, In w U -> below s g x w -> In x U) ->
  forall f1 f2 above v, NoDup above -> incl above U -> In v U ->
  length U - length above < f1 -> length U - length above < f2 ->
  settled_in L f1 s g above v = settled_in L f2 s g above v.
Proof.
  intros Hclosed f1. induction f1 as [|m1 IH]; intros f2 above v Hnd Hinc Hv K1 K2; [lia|].
  destruct f2 as [|m2]; [lia|]. cbn [settled_in].
  destruct (canonical L (values_in L (class_of s g v))) as [c|] eqn:C; [|reflexivity].
  destruct (the_head L (values_in L (class_of s g v))) as [[h k]|]; [|reflexivity].
  destruct (shape_of L c) as [|h' ps| |] eqn:Sc; try reflexivity.
  destruct (existsb (fun u => existsb (value_eqb u) (class_of s g v)) above) eqn:Above; [reflexivity|].
  assert (Out : ~ In v above).
  { intros Hin. assert (existsb (fun u => existsb (value_eqb u) (class_of s g v)) above = true); [|congruence].
    apply existsb_exists. exists v. split; [exact Hin|]. apply existsb_exists. exists v. split; [apply class_has|apply value_eqb_refl]. }
  assert (Room : length (v :: above) <= length U) by (apply NoDup_incl_length; [constructor; assumption|intros u [<-|Hu]; [exact Hv|exact (Hinc u Hu)]]).
  cbn [length] in Room.
  f_equal. apply map_ext_in. intros p Hp. apply IH.
  - constructor; assumption.
  - intros u [<-|Hu]; [exact Hv|exact (Hinc u Hu)].
  - apply (Hclosed v p Hv). exists c. split; [apply canonical_in in C; apply filter_In in C; apply C|]. unfold parts_of. now rewrite Sc.
  - cbn [length]. lia.
  - cbn [length]. lia.
Qed.

Lemma below_same s1 s2 g w v : same_classes s1 s2 g -> below s1 g w v -> below s2 g w v.
Proof. intros H (u & Hu & Hw). exists u. split; [apply H, Hu|exact Hw]. Qed.

End Reads.

(* ------------------------------------------------------------ the statement *)

Theorem reads_see_the_closure_holds L : reads_see_the_closure L.
Proof.
  intros s1 s2 g x Hl H.
  set (v := of_hole L x).
  assert (Hv : same_values (values_in L (class_of s1 g v)) (values_in L (class_of s2 g v))) by (apply filter_same; intros w; apply H).
  split.
  - unfold class_head, class_values. apply (the_head_same L _ _ Hv).
  - unfold settled_value, class_values. fold v.
    destruct (values_in L (class_of s1 g v)) as [|a r] eqn:E1, (values_in L (class_of s2 g v)) as [|b r'] eqn:E2.
    + reflexivity.
    + exfalso. apply (proj2 (Hv b)). now left.
    + exfalso. apply (proj1 (Hv a)). now left.
    + f_equal. unfold value_settled.
      set (U1 := universe L s1 [v]). set (U2 := universe L s2 [v]).
      assert (H' : same_classes s2 s1 g) by (intros u w; symmetry; apply H).
      (* Each universe is closed under what lies below in either view. *)
      assert (C1 : forall s, same_classes s1 s g -> forall w y, In w U1 -> below L s g y w -> In y U1)
        by (intros s Hs w y Hw Hy; apply (below_in_universe L Hl s1 g [v] w y Hw); apply (below_same L s s1 g); [intros u z; symmetry; apply Hs|exact Hy]).
      assert (C2 : forall s, same_classes s2 s g -> forall w y, In w U2 -> below L s g y w -> In y U2)
        by (intros s Hs w y Hw Hy; apply (below_in_universe L Hl s2 g [v] w y Hw); apply (below_same L s s2 g); [intros u z; symmetry; apply Hs|exact Hy]).
      assert (In1 : In v U1) by (apply universe_has; now left).
      assert (In2 : In v U2) by (apply universe_has; now left).
      rewrite (settled_in_same L Hl _ s1 s2 g [] v H).
      destruct (Nat.le_ge_cases (length U1) (length U2)) as [K|K].
      * apply (settled_in_fuel L Hl s2 g U1 (C1 s2 H)); [apply NoDup_nil|intros u []|exact In1|cbn [length]; unfold U1, U2 in *; lia|cbn [length]; unfold U1, U2 in *; lia].
      * apply (settled_in_fuel L Hl s2 g U2 (C2 s2 (fun u w => iff_refl _))); [apply NoDup_nil|intros u []|exact In2|cbn [length]; unfold U1, U2 in *; lia|cbn [length]; unfold U1, U2 in *; lia].
Qed.
