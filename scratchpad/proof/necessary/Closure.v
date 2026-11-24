(* `reads_see_the_closure` (EngineStatements.v), proved where a read
   reads: in a class whose values of one head have one number of parts,
   and from which the walk down the parts of its values ends.

   Both premises are properties of the closure, and the statement fails
   without either, for every language that keeps its laws
   (fixpoint/lemmas/ClosureCounterexamples.v):
   - `class_head` gives a head with the number of parts of the first value
     of that head the class lists, so a class that holds a head at two
     numbers of parts reads one or the other by the order its equations
     were told;
   - `settled_value` walks down with a fuel counted on the values of every
     group of the state, so a walk that meets its own class again stops
     where that count says.

   The proof. A read takes from a class only what its values are as a
   set: whether they hold one head, and which (`heads_in`, each head
   once); the least by an order that is strict and total (`least_by`).
   So with one number of parts per head, `class_head` reads the set
   alone; and `settled_in` at one fuel reads the classes alone. Where the
   walk ends, it ends within the number of values the fuel counts: each
   value it meets lies below a value of a class it walked through, so in
   the universe of the state, and no value is met twice on one way down.
   Past that depth more fuel changes nothing. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations Wellfounded.Transitive_Closure.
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

Lemma the_head_one vs h n : the_head L vs = Some (h, n) -> heads_in L vs = [(h, n)].
Proof. unfold the_head. destruct (heads_in L vs) as [|e [|e' rest]]; try discriminate. now intros [= ->]. Qed.

(* Two lists of the same values hold the same one head, if any. *)
Lemma the_head_same_head vs ws h n :
  same_values vs ws -> the_head L vs = Some (h, n) -> exists n', the_head L ws = Some (h, n').
Proof.
  intros H E. destruct (the_head L ws) as [[k m]|] eqn:F.
  - apply the_head_one in E, F.
    assert (In h (map fst (heads_in L ws))) as K.
    { apply heads_in_iff. assert (In h (map fst (heads_in L vs))) as K by (rewrite E; now left).
      apply heads_in_iff in K as (v & ps & Hv & Hs). exists v, ps. split; [apply H, Hv|exact Hs]. }
    rewrite F in K. destruct K as [<-|[]]. now exists m.
  - exfalso. assert (the_head L vs = None) by (apply (the_head_none_same L ws vs); [intros v; symmetry; apply H|exact F]). congruence.
Qed.

(* Where the values of each head have one number of parts, `the_head`
   reads the set alone. *)
Definition one_arity (vs : list value) : Prop :=
  forall v w h ps qs, In v vs -> In w vs -> shape_of L v = HeadOver h ps -> shape_of L w = HeadOver h qs -> length ps = length qs.

Lemma the_head_arity vs h n : the_head L vs = Some (h, n) -> exists v ps, In v vs /\ shape_of L v = HeadOver h ps /\ n = length ps.
Proof.
  intros E. apply the_head_one in E. assert (In (h, n) (heads_in L vs)) as K by (rewrite E; now left).
  rewrite heads_in_fold in K. destruct (heads_fold_from L _ _ _ _ K) as [[]|R]. exact R.
Qed.

Lemma the_head_same vs ws : same_values vs ws -> one_arity vs -> the_head L vs = the_head L ws.
Proof.
  intros H A. destruct (the_head L vs) as [[h n]|] eqn:E.
  - destruct (the_head_same_head vs ws h n H E) as (n' & F). rewrite F.
    destruct (the_head_arity _ _ _ E) as (v & ps & Hv & Hs & ->).
    destruct (the_head_arity _ _ _ F) as (w & qs & Hw & Hs' & ->).
    rewrite (A v w h ps qs Hv (proj2 (H w) Hw) Hs Hs'). reflexivity.
  - symmetry. exact (the_head_none_same L vs ws H E).
Qed.

Lemma filter_same (f : value -> bool) vs ws : same_values vs ws -> same_values (filter f vs) (filter f ws).
Proof. intros H v. rewrite !filter_In, (H v). tauto. Qed.

(* The canonical member reads the set alone. *)
Lemma canonical_same vs ws : same_values vs ws -> canonical L vs = canonical L ws.
Proof.
  intros H. pose proof Hl as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hord & _) & _).
  unfold canonical. destruct (the_head L vs) as [[h n]|] eqn:E.
  - destruct (the_head_same_head vs ws h n H E) as (n' & ->).
    apply least_by_same; [exact Hord|]. now apply filter_same.
  - assert (the_head L ws = None) as -> by exact (the_head_none_same L vs ws H E).
    now apply least_by_same.
Qed.

(* The canonical member is a value of the list, of its one head if it has one. *)
Lemma canonical_in vs c : canonical L vs = Some c -> In c vs /\ forall h n, the_head L vs = Some (h, n) -> has_head L h c = true.
Proof.
  pose proof Hl as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hord & _) & _).
  unfold canonical. destruct (the_head L vs) as [[h n]|] eqn:E; intros K.
  - apply least_by_spec in K as (K & _); [|exact Hord]. apply filter_In in K as (K1 & K2).
    split; [exact K1|]. intros h' n' [= <- <-]. exact K2.
  - apply least_by_spec in K as (K & _); [|exact Hord]. split; [exact K|discriminate].
Qed.

(* ------------------------------------------------------------ settling at one fuel *)

(* The classes of two states, as sets, in [g]'s view. *)
Definition same_classes (s1 s2 : state) g : Prop := forall v w, In w (class_of s1 g v) <-> In w (class_of s2 g v).

Lemma settled_in_same n s1 s2 g v : same_classes s1 s2 g -> settled_in L n s1 g v = settled_in L n s2 g v.
Proof.
  intros H. pose proof Hl as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hord & _) & _).
  revert v. induction n as [|n IH]; intros v; cbn [settled_in].
  - assert (Hv : same_values (values_in L (class_of s1 g v)) (values_in L (class_of s2 g v))) by (apply filter_same; intros w; apply H).
    rewrite (canonical_same _ _ Hv). destruct (canonical L _); [reflexivity|].
    rewrite (least_by_same value (value_before L) Hord _ _ (H v)). reflexivity.
  - assert (Hv : same_values (values_in L (class_of s1 g v)) (values_in L (class_of s2 g v))) by (apply filter_same; intros w; apply H).
    rewrite (canonical_same _ _ Hv). destruct (canonical L _) as [c|].
    + destruct (the_head L (values_in L (class_of s1 g v))) as [[h k]|] eqn:E.
      * destruct (the_head_same_head _ _ h k Hv E) as (k' & ->).
        destruct (shape_of L c); try reflexivity. f_equal. apply map_ext. exact IH.
      * rewrite (the_head_none_same L _ _ Hv E). reflexivity.
    + rewrite (least_by_same value (value_before L) Hord _ _ (H v)). reflexivity.
Qed.

(* ------------------------------------------------------------ settling past the walk's depth *)

(* [w] lies just below [v] in [g]'s view: a part of a value of its class. *)
Definition below (s : state) g (w v : value) : Prop := exists u, In u (class_of s g v) /\ In w (parts_of L u).

(* Every way down from [v] takes at most [n] steps. *)
Fixpoint bounded (s : state) g (n : nat) (v : value) : Prop :=
  match n with
  | 0 => forall w, ~ below s g w v
  | S m => forall w, below s g w v -> bounded s g m w
  end.

Lemma settled_in_fuel s g n v : bounded s g n v -> forall m, n <= m -> settled_in L m s g v = settled_in L n s g v.
Proof.
  pose proof Hl as ((_ & _ & _ & Hrebuild & _) & _).
  revert v. induction n as [|n IH]; intros v Hb m Hm.
  - destruct m as [|m]; [reflexivity|]. cbn [settled_in]. destruct (canonical L (values_in L (class_of s g v))) as [c|] eqn:C; [|reflexivity].
    destruct (the_head L (values_in L (class_of s g v))) as [[h k]|] eqn:E; [|reflexivity].
    destruct (shape_of L c) as [|h' ps| |] eqn:Sc; try reflexivity.
    destruct (canonical_in _ _ C) as (Hc & Hh). specialize (Hh h k E). unfold has_head in Hh. rewrite Sc in Hh.
    apply head_eqb_true in Hh as ->.
    destruct ps as [|p ps].
    + cbn. symmetry. exact (Hrebuild c h' [] Sc).
    + exfalso. apply (Hb p). exists c. split; [apply filter_In in Hc; apply Hc|]. unfold parts_of. rewrite Sc. now left.
  - destruct m as [|m]; [lia|]. cbn [settled_in].
    destruct (canonical L (values_in L (class_of s g v))) as [c|] eqn:C; [|reflexivity].
    destruct (the_head L (values_in L (class_of s g v))) as [[h k]|]; [|reflexivity].
    destruct (shape_of L c) as [|h' ps| |] eqn:Sc; try reflexivity.
    f_equal. apply map_ext_in. intros p Hp. apply IH; [|lia].
    apply Hb. exists c. split; [apply canonical_in in C as (Hc & _); apply filter_In in Hc; apply Hc|]. unfold parts_of. now rewrite Sc.
Qed.

Lemma bounded_same s1 s2 g n v : same_classes s1 s2 g -> bounded s1 g n v -> bounded s2 g n v.
Proof.
  intros H. revert v. induction n as [|n IH]; intros v Hb w (u & Hu & Hw).
  - apply (Hb w). exists u. split; [apply H, Hu|exact Hw].
  - apply IH, Hb. exists u. split; [apply H, Hu|exact Hw].
Qed.

(* ------------------------------------------------------------ the walk stays in the universe *)

Lemma below_values_has n v : In v (below_values L n v).
Proof. destruct n; now left. Qed.

(* A value below one of [below_values n a] is in it, where [n] passes [a]'s depth. *)
Lemma below_values_closed n a : depth L a < n ->
  forall w, In w (below_values L n a) -> forall p, In p (parts_of L w) -> In p (below_values L n a).
Proof.
  pose proof Hl as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hdepth) & _).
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

(* ------------------------------------------------------------ a walk that ends ends within the universe *)

Lemma acc_no_cycle {X} (R : X -> X -> Prop) a : Acc R a -> ~ clos_trans X R a a.
Proof.
  intros H. apply Acc_clos_trans in H. induction H as [a _ IH]. intros K. exact (IH a K K).
Qed.

(* A walk down from [w], where [seen] are the values met above it, takes
   at most as many more steps as [U] holds values not yet met. *)
Lemma walk_bound s g (U : list value) : (forall w x, In w U -> below s g x w -> In x U) ->
  forall w, Acc (below s g) w -> forall seen, NoDup seen -> incl seen U -> ~ In w seen -> In w U ->
  (forall u, In u seen -> clos_trans value (below s g) w u) ->
  bounded s g (length U - length seen - 1) w.
Proof.
  intros Hclosed w Hw. induction Hw as [w Hacc IH]. intros seen Hnd Hinc Hout HwU Habove.
  assert (Hw : Acc (below s g) w) by (constructor; exact Hacc).
  assert (Next : forall x, below s g x w -> In x U /\ ~ In x (w :: seen)).
  { intros x Hx. split; [exact (Hclosed w x HwU Hx)|]. intros [->|Hs].
    - exact (acc_no_cycle _ x Hw (t_step _ _ _ _ Hx)).
    - exact (acc_no_cycle _ x (Hacc x Hx) (t_trans _ _ _ _ _ (t_step _ _ _ _ Hx) (Habove x Hs))). }
  destruct (length U - length seen - 1) as [|m] eqn:K.
  - intros x Hx. destruct (Next x Hx) as (HxU & Hxo).
    assert (length (x :: w :: seen) <= length U).
    { apply NoDup_incl_length; [constructor; [exact Hxo|constructor; assumption]|].
      intros u [<-|[<-|Hu]]; [exact HxU|exact HwU|exact (Hinc u Hu)]. }
    cbn in H. lia.
  - intros x Hx. destruct (Next x Hx) as (HxU & Hxo).
    replace m with (length U - length (w :: seen) - 1) by (cbn; lia).
    apply IH; [exact Hx|constructor; assumption| |exact Hxo|exact HxU|].
    + intros u [<-|Hu]; [exact HwU|exact (Hinc u Hu)].
    + intros u [<-|Hu]; [exact (t_step _ _ _ _ Hx)|exact (t_trans _ _ _ _ _ (t_step _ _ _ _ Hx) (Habove u Hu))].
Qed.

Lemma acc_same s1 s2 g v : same_classes s1 s2 g -> Acc (below s1 g) v -> Acc (below s2 g) v.
Proof.
  intros H K. induction K as [v _ IH]. constructor. intros w (u & Hu & Hw). apply IH. exists u. split; [apply H, Hu|exact Hw].
Qed.

(* The walk from [v] ends within the fuel `value_settled` gives it. *)
Lemma value_settled_bounded s g v : Acc (below s g) v ->
  value_settled L s g v = settled_in L (length (universe L s [v]) - 1) s g v /\
  bounded s g (length (universe L s [v]) - 1) v.
Proof.
  intros Hacc. assert (Hv : In v (universe L s [v])) by (apply universe_has; now left).
  assert (B : bounded s g (length (universe L s [v]) - length (@nil value) - 1) v).
  { apply walk_bound; [intros w x; apply below_in_universe|exact Hacc|constructor|intros u []|intros []|exact Hv|intros u []]. }
  cbn [length] in B. rewrite Nat.sub_0_r in B. split; [|exact B].
  unfold value_settled. apply (settled_in_fuel s g _ v B). lia.
Qed.

End Reads.

(* ------------------------------------------------------------ the statement *)

Section Statement.
Variable L : language.

(* `reads_see_the_closure`, where the class of [x] holds each head at one
   number of parts and the walk down from [x] ends. Both premises read
   the closure alone, so they are stated of [s1]. *)
Definition reads_see_the_closure_given : Prop :=
  forall s1 s2 g x, laws L ->
    (forall v w, In w (class_of s1 g v) <-> In w (class_of s2 g v)) ->
    one_arity L (class_of s1 g (of_hole L x)) ->
    Acc (below L s1 g) (of_hole L x) ->
    class_head L s1 g x = class_head L s2 g x /\ settled_value L s1 g x = settled_value L s2 g x.

Theorem reads_see_the_closure_given_holds : reads_see_the_closure_given.
Proof.
  intros s1 s2 g x Hl H Har Hacc.
  set (v := of_hole L x).
  assert (Hv : same_values (values_in L (class_of s1 g v)) (values_in L (class_of s2 g v))) by (apply filter_same; intros w; apply H).
  split.
  - unfold class_head, class_values. apply (the_head_same L _ _ Hv).
    intros a b h ps qs Ha Hb. apply filter_In in Ha, Hb. exact (Har a b h ps qs (proj1 Ha) (proj1 Hb)).
  - unfold settled_value, class_values. fold v.
    destruct (values_in L (class_of s1 g v)) as [|a r] eqn:E1, (values_in L (class_of s2 g v)) as [|b r'] eqn:E2.
    + reflexivity.
    + exfalso. apply (proj2 (Hv b)). now left.
    + exfalso. apply (proj1 (Hv a)). now left.
    + f_equal.
      assert (Hacc2 : Acc (below L s2 g) v) by exact (acc_same L s1 s2 g v H Hacc).
      destruct (value_settled_bounded L Hl s1 g v Hacc) as (->, B1).
      destruct (value_settled_bounded L Hl s2 g v Hacc2) as (->, B2).
      set (n1 := length (universe L s1 [v]) - 1) in *. set (n2 := length (universe L s2 [v]) - 1) in *.
      rewrite (settled_in_same L Hl n1 s1 s2 g v H).
      pose proof (bounded_same L s1 s2 g n1 v H B1) as B1'.
      destruct (Nat.le_ge_cases n1 n2) as [K|K].
      * symmetry. exact (settled_in_fuel L Hl s2 g n1 v B1' n2 K).
      * exact (settled_in_fuel L Hl s2 g n2 v B2 n1 K).
Qed.

End Statement.
