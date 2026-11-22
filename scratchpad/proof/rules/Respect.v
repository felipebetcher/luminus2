(* What a machine's reads give is the same on two alike machines.

   Two alike machines (Independence.v) hold the same groups in another
   order, each group's layer holding the same of every fact. Where names
   are once (Invariants.v), a group is found by its name alike in both, so
   every read built on finding groups gives the same: a group's up, kind,
   end and cells, its chain, its frame and attempt, what it holds of a
   fact, what is made in or around it. Alike.v builds the steps on these. *)
From Stdlib Require Import List Arith Bool Permutation Lia.
From Proof Require Import Design Machine Invariants Independence Alike.
Import ListNotations.

Section Respect.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable whole : nat -> option nat.
Variable cells_of : nat -> list nat.
Variable shape_of : nat -> shape.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

(* Two group lists alike, each with its names once. *)
Definition groups_alike (gs gs' : list group) :=
  up_to group_alike gs gs' /\ NoDup (map gid gs) /\ NoDup (map gid gs').

Definition opt_alike (o o' : option group) :=
  match o, o' with Some h, Some h' => group_alike h h' | None, None => True | _, _ => False end.

Lemma find_perm_names (l l1 : list group) g :
  NoDup (map gid l) -> Permutation l l1 ->
  List.find (fun h => same_path (gid h) g) l = List.find (fun h => same_path (gid h) g) l1.
Proof.
  intros N P. induction P as [| x l l1 P IH | x y l | l l1 l2 P1 IH1 P2 IH2].
  - reflexivity.
  - simpl in *. inversion N; subst. destruct (same_path (gid x) g); [reflexivity | apply IH; assumption].
  - simpl in *. inversion N as [| ? ? Hy N1]; subst. inversion N1 as [| ? ? Hx N2]; subst.
    destruct (same_path (gid y) g) eqn:Ey, (same_path (gid x) g) eqn:Ex; try reflexivity.
    apply same_path_true in Ey, Ex. exfalso. apply Hy. left. congruence.
  - rewrite IH1 by assumption. apply IH2. apply (Permutation_NoDup (Permutation_map gid P1)). assumption.
Qed.

Lemma find_forall2 (l l' : list group) g :
  Forall2 group_alike l l' ->
  opt_alike (List.find (fun h => same_path (gid h) g) l) (List.find (fun h => same_path (gid h) g) l').
Proof.
  induction 1 as [| x x' l l' Hx F IH]; simpl; [exact I |].
  destruct Hx as [Hgid Hrest]. rewrite <- Hgid.
  destruct (same_path (gid x) g); [split; assumption | assumption].
Qed.

Lemma find_alike gs gs' g :
  groups_alike gs gs' ->
  opt_alike (List.find (fun h => same_path (gid h) g) gs) (List.find (fun h => same_path (gid h) g) gs').
Proof.
  intros [[l1 [P F]] [N N']]. rewrite (find_perm_names gs l1 g N P). apply find_forall2. assumption.
Qed.

Definition machines_alike (m m' : machine) := alike m m' /\ names_once m /\ names_once m'.

Lemma groups_of_alike m m' : machines_alike m m' -> groups_alike (groups m) (groups m').
Proof. intros [(_ & G & _) [N N']]. split; [| split]; assumption. Qed.

Lemma find_group_alike m m' g : machines_alike m m' -> opt_alike (find_group m g) (find_group m' g).
Proof. intro H. apply find_alike, groups_of_alike. assumption. Qed.

Lemma up_of_alike m m' g : machines_alike m m' -> up_of m g = up_of m' g.
Proof.
  intro H. pose proof (find_group_alike m m' g H) as F. unfold up_of.
  destruct (find_group m g), (find_group m' g); simpl in F; try contradiction; [apply F | reflexivity].
Qed.

Lemma kind_of_alike m m' g : machines_alike m m' -> kind_of m g = kind_of m' g.
Proof.
  intro H. pose proof (find_group_alike m m' g H) as F. unfold kind_of.
  destruct (find_group m g), (find_group m' g); simpl in F; try contradiction; [apply F | reflexivity].
Qed.

Lemma ends_of_alike m m' g : machines_alike m m' -> ends_of m g = ends_of m' g.
Proof.
  intro H. pose proof (find_group_alike m m' g H) as F. unfold ends_of.
  destruct (find_group m g), (find_group m' g); simpl in F; try contradiction; [apply F | reflexivity].
Qed.

Lemma layer_of_alike m m' g f : machines_alike m m' -> find (layer_of m g) f = find (layer_of m' g) f.
Proof.
  intro H. pose proof (find_group_alike m m' g H) as F. unfold layer_of.
  destruct (find_group m g), (find_group m' g); simpl in F; try contradiction; [apply F | reflexivity].
Qed.

Lemma made_of_alike m m' g c : machines_alike m m' -> In c (made_of m g) <-> In c (made_of m' g).
Proof.
  intro H. pose proof (find_group_alike m m' g H) as F. unfold made_of.
  destruct (find_group m g), (find_group m' g); simpl in F; try contradiction; [apply F | reflexivity].
Qed.

Lemma length_groups_alike m m' : machines_alike m m' -> length (groups m) = length (groups m').
Proof.
  intros [(_ & [l1 [P F]] & _) _]. rewrite (Permutation_length P). apply (Forall2_length F).
Qed.

Lemma chain_alike m m' g : machines_alike m m' -> chain m g = chain m' g.
Proof.
  intro H. unfold chain. rewrite (length_groups_alike m m' H).
  symmetry. apply climb_agree. intros x _. symmetry. apply up_of_alike. assumption.
Qed.

Lemma within_alike m m' g a : machines_alike m m' -> within m g a = within m' g a.
Proof. intro H. unfold within. rewrite (chain_alike m m' g H). reflexivity. Qed.

Lemma strictly_alike m m' g a : machines_alike m m' -> strictly m g a = strictly m' g a.
Proof. intro H. unfold strictly. rewrite (within_alike m m' g a H). reflexivity. Qed.

Lemma through_alike m m' g : machines_alike m m' -> through m g = through m' g.
Proof. intro H. unfold through. rewrite (kind_of_alike m m' g H). reflexivity. Qed.

Lemma is_block_alike m m' g : machines_alike m m' -> is_block m g = is_block m' g.
Proof. intro H. unfold is_block. rewrite (kind_of_alike m m' g H). reflexivity. Qed.

Lemma filter_ext_in {A} (p q : A -> bool) l : (forall x, In x l -> p x = q x) -> filter p l = filter q l.
Proof. induction l as [| x l IH]; intro H; simpl; [reflexivity |]. rewrite (H x (or_introl eq_refl)), IH; auto. intros; apply H; right; assumption. Qed.

Lemma frame_of_alike m m' g : machines_alike m m' -> frame_of m g = frame_of m' g.
Proof.
  intro H. unfold frame_of. rewrite (chain_alike m m' g H). f_equal.
  apply filter_ext_in. intros x _. rewrite (through_alike m m' x H). reflexivity.
Qed.

Lemma upto_frame_alike m m' l : machines_alike m m' -> upto_frame m l = upto_frame m' l.
Proof. intro H. induction l as [| x l IH]; simpl; [reflexivity |]. rewrite (through_alike m m' x H), IH. reflexivity. Qed.

Lemma to_frame_alike m m' g : machines_alike m m' -> to_frame m g = to_frame m' g.
Proof. intro H. unfold to_frame. rewrite (chain_alike m m' g H). apply upto_frame_alike. assumption. Qed.

Lemma upto_round_alike m m' l : machines_alike m m' -> upto_round m l = upto_round m' l.
Proof. intro H. induction l as [| x l IH]; simpl; [reflexivity |]. rewrite (kind_of_alike m m' x H), IH. reflexivity. Qed.

Lemma attempt_of_alike m m' g : machines_alike m m' -> attempt_of m g = attempt_of m' g.
Proof.
  intro H. unfold attempt_of. rewrite (chain_alike m m' g H). f_equal.
  apply filter_ext_in. intros x _. rewrite (kind_of_alike m m' x H). reflexivity.
Qed.

Lemma held_in_alike m m' gs f : machines_alike m m' -> held_in improve m gs f = held_in improve m' gs f.
Proof.
  intro H. unfold held_in. induction gs as [| x gs IH]; simpl; [reflexivity |].
  rewrite IH, (layer_of_alike m m' x f H). reflexivity.
Qed.



Lemma existsb_perm {A} (p : A -> bool) l l' : Permutation l l' -> existsb p l = existsb p l'.
Proof.
  induction 1; simpl; try reflexivity; [congruence | | congruence].
  destruct (p x), (p y); reflexivity.
Qed.

Lemma up_to_eq {A} (l l' : list A) : up_to eq l l' -> Permutation l l'.
Proof.
  intros [l1 [P F]]. assert (l1 = l') by (clear P; induction F; congruence). subst. assumption.
Qed.

Lemma gone_alike m m' b : machines_alike m m' -> gone m b = gone m' b.
Proof. intros [(_ & _ & _ & _ & _ & V) _]. unfold gone. apply existsb_perm, up_to_eq. assumption. Qed.



Lemma existsb_ext_in {A} (p q : A -> bool) l : (forall x, In x l -> p x = q x) -> existsb p l = existsb q l.
Proof. induction l as [| x l IH]; intro H; simpl; [reflexivity |]. rewrite (H x (or_introl eq_refl)), IH; auto. intros; apply H; right; assumption. Qed.

Lemma existsb_in_iff (p : nat -> bool) l l' : (forall c, In c l <-> In c l') -> existsb p l = existsb p l'.
Proof.
  intro H. destruct (existsb p l) eqn:E; symmetry.
  - apply existsb_exists in E as [c [Hc Pc]]. apply existsb_exists. exists c. split; [apply H |]; assumption.
  - apply not_true_iff_false. intro E'. apply existsb_exists in E' as [c [Hc Pc]].
    assert (existsb p l = true) by (apply existsb_exists; exists c; split; [apply H |]; assumption). congruence.
Qed.

Lemma made_here_alike m m' g f : machines_alike m m' -> made_here m g f = made_here m' g f.
Proof.
  intro H. unfold made_here. rewrite (frame_of_alike m m' g H), (kind_of_alike m m' _ H), (to_frame_alike m m' g H).
  destruct (fact_of_code f); [reflexivity |].
  apply existsb_ext_in. intros x _. apply existsb_in_iff. intro c. apply made_of_alike. assumption.
Qed.

(* A predicate over groups that reads a group only by what alike keeps. *)
Lemma existsb_groups_alike m m' (p p' : group -> bool) :
  machines_alike m m' -> (forall h h', group_alike h h' -> p h = p' h') ->
  existsb p (groups m) = existsb p' (groups m').
Proof.
  intros [(_ & [l1 [P F]] & _) _] Hp. rewrite (existsb_perm p _ _ P).
  clear P. induction F as [| x y l l' Hxy F IH]; simpl; [reflexivity |]. rewrite (Hp x y Hxy), IH. reflexivity.
Qed.

Lemma made_inside_alike m m' g f : machines_alike m m' -> made_inside m g f = made_inside m' g f.
Proof.
  intro H. unfold made_inside. destruct (fact_of_code f) as [b n | c].
  - apply existsb_groups_alike; [assumption |]. intros h h' (Hg & _ & Hk & _).
    rewrite Hk, Hg. destruct (kind h'); try reflexivity; rewrite (within_alike m m' _ g H); reflexivity.
  - apply existsb_groups_alike; [assumption |]. intros h h' (Hg & _ & _ & _ & _ & _ & Hm).
    rewrite Hg, (within_alike m m' _ g H). f_equal. apply existsb_in_iff. assumption.
Qed.

Lemma find_ext {A} (p q : A -> bool) l : (forall x, p x = q x) -> List.find p l = List.find q l.
Proof. intro H. induction l as [| x l IH]; simpl; [reflexivity |]. rewrite H, IH. reflexivity. Qed.

Lemma round_around_alike m m' h : machines_alike m m' -> round_around m h = round_around m' h.
Proof.
  intro H. unfold round_around. rewrite (chain_alike m m' h H). apply find_ext. intro x. unfold is_round.
  rewrite (kind_of_alike m m' x H). reflexivity.
Qed.

Lemma held_alike m m' g f : machines_alike m m' -> held improve m g f = held improve m' g f.
Proof.
  intro H. unfold held. rewrite (chain_alike m m' g H).
  rewrite (filter_ext_in (fun h => match round_around m h with Some r => made_inside m r f | None => true end)
                         (fun h => match round_around m' h with Some r => made_inside m' r f | None => true end))
    by (intros x _; rewrite (round_around_alike m m' x H); destruct (round_around m' x); [apply made_inside_alike |]; auto).
  apply held_in_alike. assumption.
Qed.

Lemma seen_alike m m' t f : machines_alike m m' -> seen improve m t f = seen improve m' t f.
Proof.
  intro H. unfold seen. rewrite (held_alike m m' _ f H). destruct (fact_of_code f); [| reflexivity].
  rewrite (gone_alike m m' _ H). reflexivity.
Qed.

Lemma made_around_alike m m' g f : machines_alike m m' -> made_around m g f = made_around m' g f.
Proof.
  intro H. unfold made_around. destruct (fact_of_code f); [reflexivity |]. rewrite (chain_alike m m' g H).
  apply existsb_ext_in. intros x _. apply existsb_in_iff. intro c. apply made_of_alike. assumption.
Qed.

(* ------------------------------------------------------------ edits *)

Lemma without_perm {A} (l : list A) i x : nth_error l i = Some x -> Permutation l (x :: without i l).
Proof.
  unfold without. revert i; induction l as [| y l IH]; intros [| i] H; simpl in *; try discriminate.
  - injection H as ->. apply Permutation_refl.
  - specialize (IH i H). eapply Permutation_trans; [apply perm_skip, IH | apply perm_swap].
Qed.

Lemma without_alike {A} (l l' : list A) i i' x :
  Permutation l l' -> nth_error l i = Some x -> nth_error l' i' = Some x -> Permutation (without i l) (without i' l').
Proof.
  intros P H H'. apply (Permutation_cons_inv (a := x)).
  eapply Permutation_trans; [apply Permutation_sym, without_perm; eassumption |].
  eapply Permutation_trans; [apply P | apply without_perm; assumption].
Qed.

Lemma perm_up_to {A} (l l' : list A) : Permutation l l' -> up_to eq l l'.
Proof. intro P. exists l'. split; [assumption |]. clear P. induction l'; constructor; [reflexivity | assumption]. Qed.

Lemma alike_tasks m m' ts ts' :
  alike m m' -> Permutation ts ts' -> alike (with_tasks m ts) (with_tasks m' ts').
Proof. intros (A & B & C & D & E & F) P. split; [apply perm_up_to; assumption | repeat split; assumption]. Qed.

Lemma replace_alike m m' i i' t ts :
  alike m m' -> nth_error (tasks m) i = Some t -> nth_error (tasks m') i' = Some t ->
  alike (replace m i ts) (replace m' i' ts).
Proof.
  intros H Hi Hi'. unfold replace. apply alike_tasks; [assumption |].
  apply Permutation_app_head. eapply without_alike; [apply up_to_eq, H | eassumption | eassumption].
Qed.

Lemma machines_alike_tasks m m' ts ts' :
  machines_alike m m' -> Permutation ts ts' -> machines_alike (with_tasks m ts) (with_tasks m' ts').
Proof. intros [H [N N']] P. split; [apply alike_tasks; assumption | split; assumption]. Qed.

Lemma machines_alike_replace m m' i i' t ts :
  machines_alike m m' -> nth_error (tasks m) i = Some t -> nth_error (tasks m') i' = Some t ->
  machines_alike (replace m i ts) (replace m' i' ts).
Proof. intros [H [N N']] Hi Hi'. split; [eapply replace_alike; eassumption | split; assumption]. Qed.

(* A group set in place of the one of its name, alike in both. *)
Lemma forall2_map_set (l l' : list group) h h' :
  Forall2 group_alike l l' -> group_alike h h' ->
  Forall2 group_alike (map (fun x => if same_path (gid x) (gid h) then h else x) l)
                      (map (fun x => if same_path (gid x) (gid h') then h' else x) l').
Proof.
  intros F Hh. destruct Hh as [Hg Hr]. induction F as [| x x' l l' Hx F IH]; simpl; constructor; [| assumption].
  destruct Hx as [Hxg Hxr]. rewrite Hxg, Hg. destruct (same_path (gid x') (gid h')); [split |  split]; assumption.
Qed.

Lemma map_perm_ext {A B} (f : A -> B) l l' : Permutation l l' -> Permutation (map f l) (map f l').
Proof. apply Permutation_map. Qed.

Lemma names_set_group m h : names_once m -> names_once (set_group m h).
Proof.
  unfold names_once, set_group, with_groups; simpl. rewrite map_map.
  assert (E : map (fun x => gid (if same_path (gid x) (gid h) then h else x)) (groups m) = map gid (groups m)).
  { apply map_ext. intro x. destruct (same_path (gid x) (gid h)) eqn:E; [apply same_path_true in E; congruence | reflexivity]. }
  rewrite E. auto.
Qed.

Lemma set_group_alike m m' h h' :
  machines_alike m m' -> group_alike h h' -> machines_alike (set_group m h) (set_group m' h').
Proof.
  intros [(A & [l1 [P F]] & C & D & E & V) [N N']] Hh. split; [| split; apply names_set_group; assumption].
  unfold set_group, with_groups. split; [assumption | split; [| repeat split; assumption]]; simpl.
  exists (map (fun x => if same_path (gid x) (gid h) then h else x) l1). split.
  - apply Permutation_map. assumption.
  - apply forall2_map_set; assumption.
Qed.

Lemma tell_in_alike m m' g f v : machines_alike m m' -> machines_alike (tell_in m g f v) (tell_in m' g f v).
Proof.
  intro H. pose proof (find_group_alike m m' g H) as F. unfold tell_in.
  destruct (find_group m g) as [h |], (find_group m' g) as [h' |]; simpl in F; try contradiction; [| assumption].
  apply set_group_alike; [assumption |].
  destruct F as (Hg & Hu & Hk & Hm & [He Hfz] & Hl & Hc). unfold group_alike, layer_alike; simpl.
  repeat split; try assumption; [| apply Hc | apply Hc].
  intro x. simpl. destruct (Nat.eqb x f); [reflexivity | apply Hl].
Qed.

(* Told alike: the same refusal, or alike machines. *)
Definition opt_machines_alike (o o' : option machine) :=
  match o, o' with Some x, Some x' => machines_alike x x' | None, None => True | _, _ => False end.

Lemma told_in_alike m m' g f v : machines_alike m m' -> opt_machines_alike (told_in improve shape_of m g f v) (told_in improve shape_of m' g f v).
Proof.
  intro H. unfold told_in. rewrite (chain_alike m m' g H), (upto_round_alike m m' _ H), (held_in_alike m m' _ f H),
    (layer_of_alike m m' g f H).
  destruct (match held_in improve m' (upto_round m' (chain m' g)) f with
            | Some w => match improve f w v with Some _ => true | None => false end | None => true end); simpl; [| exact I].
  destruct (find (layer_of m' g) f) as [o |]; [| apply tell_in_alike; assumption].
  destruct (improve f o v) as [x |]; [| exact I]. destruct (Nat.eqb x o); [assumption | apply tell_in_alike; assumption].
Qed.

(* ------------------------------------------------------------ lists up to order *)

Lemma Permutation_filter {A} (p : A -> bool) l l' : Permutation l l' -> Permutation (filter p l) (filter p l').
Proof.
  induction 1; simpl; try constructor; auto.
  - destruct (p x); [apply perm_skip |]; assumption.
  - destruct (p x), (p y); try apply perm_swap; try apply perm_skip; apply Permutation_refl.
  - eapply Permutation_trans; eassumption.
Qed.

Lemma forall2_filter {A} (R : A -> A -> Prop) (p p' : A -> bool) l l' :
  (forall x y, R x y -> p x = p' y) -> Forall2 R l l' -> Forall2 R (filter p l) (filter p' l').
Proof.
  intros Hp F. induction F as [| x y l l' Hxy F IH]; simpl; [constructor |].
  rewrite (Hp x y Hxy). destruct (p' y); [constructor |]; assumption.
Qed.

Lemma up_to_filter {A} (R : A -> A -> Prop) (p p' : A -> bool) l l' :
  (forall x y, R x y -> p x = p' y) -> up_to R l l' -> up_to R (filter p l) (filter p' l').
Proof.
  intros Hp [l1 [P F]]. exists (filter p l1). split; [apply Permutation_filter; assumption | apply forall2_filter; assumption].
Qed.

Lemma forall2_map {A} (R : A -> A -> Prop) (f f' : A -> A) l l' :
  (forall x y, R x y -> R (f x) (f' y)) -> Forall2 R l l' -> Forall2 R (map f l) (map f' l').
Proof. intros Hf F. induction F; simpl; constructor; auto. Qed.

Lemma up_to_map {A} (R : A -> A -> Prop) (f f' : A -> A) l l' :
  (forall x y, R x y -> R (f x) (f' y)) -> up_to R l l' -> up_to R (map f l) (map f' l').
Proof.
  intros Hf [l1 [P F]]. exists (map f l1). split; [apply Permutation_map; assumption | apply forall2_map; assumption].
Qed.

Lemma up_to_app {A} (R : A -> A -> Prop) a a' b b' : up_to R a a' -> up_to R b b' -> up_to R (a ++ b) (a' ++ b').
Proof.
  intros [a1 [Pa Fa]] [b1 [Pb Fb]]. exists (a1 ++ b1). split; [apply Permutation_app; assumption | apply Forall2_app; assumption].
Qed.

Lemma up_to_cons {A} (R : A -> A -> Prop) x x' l l' : R x x' -> up_to R l l' -> up_to R (x :: l) (x' :: l').
Proof. intros Hx [l1 [P F]]. exists (x :: l1). split; [apply perm_skip; assumption | constructor; assumption]. Qed.

(* The first of a list keyed once, found alike in a list alike to it. *)
Lemma find_up_to {A} (R : A -> A -> Prop) (key : A -> list nat) g la la' :
  (forall x y, R x y -> key x = key y) -> NoDup (map key la) -> up_to R la la' ->
  match List.find (fun e => same_path (key e) g) la, List.find (fun e => same_path (key e) g) la' with
  | Some x, Some x' => R x x' | None, None => True | _, _ => False end.
Proof.
  intros Hk N [l1 [P F]].
  assert (E : List.find (fun e => same_path (key e) g) la = List.find (fun e => same_path (key e) g) l1).
  { clear F. induction P as [| x l l1 P IH | x y l | l l1 l2 P1 IH1 P2 IH2]; simpl in *.
    - reflexivity.
    - inversion N; subst. destruct (same_path (key x) g); [reflexivity | apply IH; assumption].
    - inversion N as [| ? ? Hy N1]; subst. inversion N1 as [| ? ? Hx N2]; subst.
      destruct (same_path (key y) g) eqn:Ey, (same_path (key x) g) eqn:Ex; try reflexivity.
      apply same_path_true in Ey, Ex. exfalso. apply Hy. left. congruence.
    - rewrite IH1 by assumption. apply IH2. apply (Permutation_NoDup (Permutation_map key P1)). assumption. }
  rewrite E. clear E P N. induction F as [| x y l l' Hxy F IH]; simpl; [exact I |].
  rewrite (Hk x y Hxy). destruct (same_path (key y) g); [assumption | assumption].
Qed.

Lemma up_to_eq_perm {A} (l l' : list A) : up_to eq l l' <-> Permutation l l'.
Proof. split; [apply up_to_eq | apply perm_up_to]. Qed.

(* ------------------------------------------------------------ ending groups *)

Definition alike_with (m m' : machine) := alike m m' /\ names_once m /\ names_once m' /\
  NoDup (map (fun e => fst (fst e)) (awaiting m)) /\ NoDup (map (fun e => fst (fst e)) (awaiting m')) /\
  NoDup (map trial_of (aside m)) /\ NoDup (map trial_of (aside m')).

Lemma alike_with_machines m m' : alike_with m m' -> machines_alike m m'.
Proof. intros (H & N & N' & _). split; [| split]; assumption. Qed.

Lemma cleared_alike m m' g : machines_alike m m' -> alike (cleared m g) (cleared m' g).
Proof.
  intro H. pose proof H as [(A & G & W & I & X & V) _]. unfold cleared.
  split; [| split; [| split; [| split; [| split]]]]; simpl.
  - apply up_to_filter; [| assumption]. intros x y ->. rewrite (within_alike m m' _ g H). reflexivity.
  - apply up_to_filter; [| assumption]. intros x y (Hg & _). rewrite Hg, (within_alike m m' _ g H). reflexivity.
  - apply up_to_filter; [| assumption]. intros x y ->. rewrite (within_alike m m' _ g H). reflexivity.
  - apply up_to_filter; [| assumption]. intros x y ->. rewrite (within_alike m m' _ g H). reflexivity.
  - apply up_to_filter; [| assumption]. intros x y Hxy. inversion Hxy; subst; simpl. rewrite (within_alike m m' _ g H). reflexivity.
  - assumption.
Qed.

Lemma names_filter_groups m m' p : names_once m -> groups m' = filter p (groups m) -> names_once m'.
Proof.
  unfold names_once. intros N E. rewrite E. clear E. induction (groups m) as [| x l IH]; simpl in *; [constructor |].
  inversion N as [| ? ? Hx N1]; subst. destruct (p x); simpl; [constructor; [| apply IH; assumption] | apply IH; assumption].
  intro Hin. apply Hx. apply in_map_iff in Hin as [y [Hy Hin]]. apply filter_In in Hin as [Hin _]. rewrite <- Hy. apply in_map. assumption.
Qed.

Lemma rehomed_alike m m' g n : machines_alike m m' -> alike (rehomed m g n) (rehomed m' g n).
Proof.
  intros [(A & G & W & I & X & V) _]. unfold rehomed.
  split; [| split; [| split; [| split; [| split]]]]; simpl; try assumption.
  - apply up_to_map; [| assumption]. intros x y ->. reflexivity.
  - apply up_to_map; [| assumption]. intros x y (Hg & Hu & Hk & Hm & [He Hfz] & Hl & Hc).
    unfold group_alike; simpl. rewrite Hu. repeat split; first [reflexivity | assumption | apply Hc].
  - apply up_to_map; [| assumption]. intros x y ->. reflexivity.
  - apply up_to_map; [| assumption]. intros x y ->. reflexivity.
Qed.

Lemma resume_alike m m' g r a :
  alike m m' -> NoDup (map (fun e => fst (fst e)) (awaiting m)) -> alike (resume m g r a) (resume m' g r a).
Proof.
  intros H N. pose proof H as (A & G & W & I & X & V). unfold resume.
  pose proof (find_up_to eq (fun e => fst (fst e)) g (awaiting m) (awaiting m') (fun x y E => f_equal _ E) N W) as F.
  cbv beta in F.
  destruct (List.find (fun e => same_path (fst (fst e)) g) (awaiting m)) as [[[x k] t] |],
           (List.find (fun e => same_path (fst (fst e)) g) (awaiting m')) as [[[x' k'] t'] |];
    try contradiction; [| assumption].
  injection F as -> -> ->. unfold with_awaiting, with_tasks.
  split; [| split; [| split; [| split; [| split]]]]; simpl; try assumption.
  - apply up_to_cons; [reflexivity | assumption].
  - apply up_to_filter; [| assumption]. intros u v ->. reflexivity.
Qed.

Lemma alike_said m m' s s' : alike m m' -> alike (with_said m s) (with_said m' s').
Proof. intros (A & G & W & I & X & V). split; [| split; [| split; [| split; [| split]]]]; assumption. Qed.

Lemma alike_verdicts m m' vs vs' : alike m m' -> up_to eq vs vs' -> alike (with_verdicts m vs) (with_verdicts m' vs').
Proof. intros (A & G & W & I & X & V) Hv. split; [| split; [| split; [| split; [| split]]]]; assumption. Qed.

Lemma find_filter_hd {A} (p : A -> bool) l : List.find p l = hd_error (filter p l).
Proof. induction l as [| x l IH]; simpl; [reflexivity | destruct (p x); [reflexivity | assumption]]. Qed.

Lemma perm_short {A} (l l' : list A) : Permutation l l' -> length l <= 1 -> l = l'.
Proof.
  intros P Hl. destruct l as [| x [| y l]]; simpl in Hl.
  - symmetry. apply Permutation_nil. assumption.
  - symmetry. apply Permutation_length_1_inv. assumption.
  - lia.
Qed.

(* The one entry of a key, found alike where there is at most one. *)
Lemma find_up_to_one {A} (R : A -> A -> Prop) (key : A -> list nat) g la la' :
  (forall x y, R x y -> key x = key y) -> length (filter (fun e => same_path (key e) g) la) <= 1 -> up_to R la la' ->
  match List.find (fun e => same_path (key e) g) la, List.find (fun e => same_path (key e) g) la' with
  | Some x, Some x' => R x x' | None, None => True | _, _ => False end.
Proof.
  intros Hk N [l1 [P F]]. rewrite !find_filter_hd.
  rewrite (perm_short _ _ (Permutation_filter (fun e => same_path (key e) g) _ _ P) N).
  clear N P. induction F as [| x y l l' Hxy F IH]; simpl; [exact I |].
  rewrite (Hk x y Hxy). destruct (same_path (key y) g); simpl; [assumption | assumption].
Qed.

Lemma resume_alike_one m m' g r a :
  alike m m' -> length (filter (fun e => same_path (fst (fst e)) g) (awaiting m)) <= 1 ->
  alike (resume m g r a) (resume m' g r a).
Proof.
  intros H N. pose proof H as (A & G & W & I & X & V). unfold resume.
  pose proof (find_up_to_one eq (fun e => fst (fst e)) g (awaiting m) (awaiting m') (fun x y E => f_equal _ E) N W) as F.
  cbv beta in F.
  destruct (List.find (fun e => same_path (fst (fst e)) g) (awaiting m)) as [[[x k] t] |],
           (List.find (fun e => same_path (fst (fst e)) g) (awaiting m')) as [[[x' k'] t'] |];
    try contradiction; [| assumption].
  injection F as -> -> ->. unfold with_awaiting, with_tasks.
  split; [| split; [| split; [| split; [| split]]]]; simpl; try assumption.
  - apply up_to_cons; [reflexivity | assumption].
  - apply up_to_filter; [| assumption]. intros u v ->. reflexivity.
Qed.

Lemma filter_le {A} (p : A -> bool) l : length (filter p l) <= length l.
Proof. induction l; simpl; [lia | destruct (p a); simpl; lia]. Qed.

Lemma filter_filter_le {A} (p q : A -> bool) l : length (filter p (filter q l)) <= length (filter p l).
Proof. induction l as [| x l IH]; simpl; [lia |]. destruct (q x); simpl; destruct (p x); simpl; lia. Qed.

Lemma filter_none {A} (p : A -> bool) l : (forall x, In x l -> p x = false) -> filter p l = [].
Proof. induction l as [| x l IH]; intro H; simpl; [reflexivity |]. rewrite (H x (or_introl eq_refl)). apply IH. intros; apply H; right; assumption. Qed.

(* What a trial set aside goes back to its frame, and the waiter goes on. *)
Lemma restore_resume_alike m m' m1 m1' g r :
  alike m m' ->
  length (filter (fun e => same_path (trial_of e) g) (aside m)) <= 1 -> asides_fresh m ->
  alike m1 m1' -> length (filter (fun e => same_path (fst (fst e)) g) (awaiting m1)) <= 1 ->
  alike (resume (match List.find (fun e => same_path (trial_of e) g) (aside m) with
                 | Some (Aside _ (Saved ts gs ws its xs)) =>
                     Machine (ts ++ tasks m1) (gs ++ groups m1) (ws ++ awaiting m1) (its ++ items m1) (xs ++ aside m1)
                             (verdicts m1) (said m1) (steps m1)
                 | None => m1 end) g r None)
        (resume (match List.find (fun e => same_path (trial_of e) g) (aside m') with
                 | Some (Aside _ (Saved ts gs ws its xs)) =>
                     Machine (ts ++ tasks m1') (gs ++ groups m1') (ws ++ awaiting m1') (its ++ items m1') (xs ++ aside m1')
                             (verdicts m1') (said m1') (steps m1')
                 | None => m1' end) g r None).
Proof.
  intros (A & G & W & I & X & V) Nx Fr H1 N1.
  pose proof (find_up_to_one aside_alike trial_of g (aside m) (aside m')
                (fun x y Hxy => match Hxy with aside_alike_parts _ _ _ _ => eq_refl end) Nx X) as F.
  destruct (List.find (fun e => same_path (trial_of e) g) (aside m)) as [[x [ts gs ws its xs]] |] eqn:E,
           (List.find (fun e => same_path (trial_of e) g) (aside m')) as [[x' [ts' gs' ws' its' xs']] |];
    try contradiction.
  - inversion F as [? ? ? Hs]; subst. inversion Hs as [? ? ? ? ? ? ? ? ? ? Ht Hg Hw Hi Hx]; subst.
    apply resume_alike_one.
    + destruct H1 as (A1 & G1 & W1 & I1 & X1 & V1).
      split; [| split; [| split; [| split; [| split]]]]; simpl; try apply up_to_app; assumption.
    + simpl. rewrite filter_app, (filter_none _ ws), app_nil_l; [assumption |].
      intros e He. apply find_some in E as [Ein Ex]. simpl in Ex. apply same_path_true in Ex.
      destruct (same_path (fst (fst e)) g) eqn:Eg; [| reflexivity]. apply same_path_true in Eg.
      exfalso. apply (Fr _ _ _ _ _ _ Ein e He). congruence.
  - apply resume_alike_one; assumption.
Qed.

Lemma ended_alike m m' g why why' r :
  machines_alike m m' -> (why = None <-> why' = None) ->
  length (filter (fun e => same_path (fst (fst e)) g) (awaiting m)) <= 1 ->
  length (filter (fun e => same_path (trial_of e) g) (aside m)) <= 1 ->
  asides_fresh m ->
  alike (ended m g why r) (ended m' g why' r).
Proof.
  intros H Hw Nw Nx Fr. pose proof H as [Hm _]. unfold ended. cbv zeta.
  assert (H0 : alike (cleared m g) (cleared m' g)) by (apply cleared_alike; assumption).
  assert (N0 : length (filter (fun e => same_path (fst (fst e)) g) (awaiting (cleared m g))) <= 1).
  { unfold cleared; simpl. eapply Nat.le_trans; [apply filter_filter_le | assumption]. }
  rewrite <- (kind_of_alike m m' g H).
  destruct why, why'; [| destruct Hw as [_ Hw]; discriminate Hw; reflexivity | destruct Hw as [Hw _]; discriminate (Hw eq_refl) |];
  destruct (kind_of m g);
    apply restore_resume_alike; try assumption;
    repeat first [assumption | apply alike_said | apply alike_verdicts
                 | apply up_to_cons; [reflexivity | apply (proj2 (proj2 (proj2 (proj2 (proj2 H0)))))]
                 | apply H0 | apply Hm].
Qed.

(* ------------------------------------------------------------ telling *)

Lemma same_path_refl a : same_path a a = true.
Proof. apply same_path_true; reflexivity. Qed.

(* A tell's edit: the group's layer with one more entry, or nothing. *)
Lemma tell_in_groups m g f x :
  groups (tell_in m g f x) =
  match find_group m g with
  | Some h => map (fun y => if same_path (gid y) (gid h) then Group (gid h) (up h) (kind h) ((f, x) :: layer h) (made h) (main h) (ends h) (frozen h) else y) (groups m)
  | None => groups m end.
Proof. unfold tell_in. destruct (find_group m g); reflexivity. Qed.

Lemma find_map_set_other (l : list group) (h h' : group) g :
  gid h' = gid h -> same_path (gid h) g = false ->
  List.find (fun y => same_path (gid y) g) (map (fun y => if same_path (gid y) (gid h) then h' else y) l) =
  List.find (fun y => same_path (gid y) g) l.
Proof.
  intros Hg Hn. induction l as [| y l IH]; simpl; [reflexivity |].
  destruct (same_path (gid y) (gid h)) eqn:E; simpl.
  - apply same_path_true in E. rewrite Hg, Hn, E, Hn. assumption.
  - rewrite IH. reflexivity.
Qed.

Lemma find_map_set_same (l : list group) (h h' : group) g :
  gid h' = gid h -> same_path (gid h) g = true -> In h l ->
  List.find (fun y => same_path (gid y) g) (map (fun y => if same_path (gid y) (gid h) then h' else y) l) = Some h'.
Proof.
  intros Hg Hs Hin. apply same_path_true in Hs. induction l as [| y l IH]; simpl in *; [contradiction |].
  destruct (same_path (gid y) (gid h)) eqn:E; simpl.
  - rewrite Hg, Hs, same_path_refl. reflexivity.
  - assert (Ey : same_path (gid y) g = false) by (rewrite <- Hs; assumption). rewrite Ey.
    apply IH. destruct Hin as [-> | Hin]; [rewrite same_path_refl in E; discriminate | assumption].
Qed.

Definition told_group (h : group) f x := Group (gid h) (up h) (kind h) ((f, x) :: layer h) (made h) (main h) (ends h) (frozen h).

Lemma find_group_set m h h' g :
  gid h' = gid h -> In h (groups m) ->
  find_group (set_group m h') g = if same_path (gid h) g then Some h' else find_group m g.
Proof.
  intros Hg Hin. unfold find_group at 1, set_group, with_groups; simpl. rewrite Hg.
  destruct (same_path (gid h) g) eqn:E.
  - apply (find_map_set_same _ h h' g Hg E Hin).
  - apply (find_map_set_other _ h h' g Hg E).
Qed.

Lemma find_group_tell_in m u f x g :
  find_group (tell_in m u f x) g =
  match find_group m g with Some h0 => Some (if same_path g u then told_group h0 f x else h0) | None => None end.
Proof.
  unfold tell_in. destruct (find_group m u) as [h |] eqn:Eu.
  - pose proof Eu as Eu'. apply find_group_some in Eu' as [Hin Hg].
    change (Group (gid h) (up h) (kind h) ((f, x) :: layer h) (made h) (main h) (ends h) (frozen h)) with (told_group h f x).
    rewrite (find_group_set m h (told_group h f x) g eq_refl Hin).
    destruct (same_path (gid h) g) eqn:E.
    + apply same_path_true in E. subst g. rewrite Hg, Eu, same_path_refl. reflexivity.
    + destruct (find_group m g); [| reflexivity]. rewrite Hg in E.
      destruct (same_path g u) eqn:E2; [| reflexivity]. apply same_path_true in E2. subst. rewrite same_path_refl in E. discriminate.
  - destruct (find_group m g) eqn:Eg; [| reflexivity]. destruct (same_path g u) eqn:E2; [| reflexivity].
    apply same_path_true in E2. subst. congruence.
Qed.

Lemma up_of_tell_in m u f x g : up_of (tell_in m u f x) g = up_of m g.
Proof. unfold up_of. rewrite find_group_tell_in. destruct (find_group m g); [destruct (same_path g u) |]; reflexivity. Qed.

Lemma kind_of_tell_in m u f x g : kind_of (tell_in m u f x) g = kind_of m g.
Proof. unfold kind_of. rewrite find_group_tell_in. destruct (find_group m g); [destruct (same_path g u) |]; reflexivity. Qed.

Lemma made_of_tell_in m u f x g : made_of (tell_in m u f x) g = made_of m g.
Proof. unfold made_of. rewrite find_group_tell_in. destruct (find_group m g); [destruct (same_path g u) |]; reflexivity. Qed.

Lemma layer_of_tell_in_other m u f x g f' : f' <> f -> find (layer_of (tell_in m u f x) g) f' = find (layer_of m g) f'.
Proof.
  intro Hf. unfold layer_of. rewrite find_group_tell_in. destruct (find_group m g); [| reflexivity].
  destruct (same_path g u); [| reflexivity]. simpl. apply Nat.eqb_neq in Hf. rewrite Hf. reflexivity.
Qed.

Lemma length_groups_tell_in m u f x : length (groups (tell_in m u f x)) = length (groups m).
Proof. unfold tell_in. destruct (find_group m u); [unfold set_group, with_groups; simpl; apply length_map | reflexivity]. Qed.

Lemma chain_tell_in m u f x g : chain (tell_in m u f x) g = chain m g.
Proof. unfold chain. rewrite length_groups_tell_in. apply climb_agree. intros y _. apply up_of_tell_in. Qed.

Lemma upto_round_tell_in m u f x l : upto_round (tell_in m u f x) l = upto_round m l.
Proof. induction l as [| y l IH]; simpl; [reflexivity |]. rewrite kind_of_tell_in, IH. reflexivity. Qed.

Lemma held_in_tell_in_other m u f x gs f' : f' <> f -> held_in improve (tell_in m u f x) gs f' = held_in improve m gs f'.
Proof.
  intro Hf. unfold held_in. induction gs as [| y gs IH]; simpl; [reflexivity |]. rewrite IH, (layer_of_tell_in_other m u f x y f' Hf). reflexivity.
Qed.

(* A tell changes nothing a tell of another fact reads. *)
Lemma told_in_shape m u f v m1 :
  told_in improve shape_of m u f v = Some m1 -> m1 = m \/ exists x, m1 = tell_in m u f x.
Proof.
  unfold told_in. destruct (match held_in improve m (upto_round m (chain m u)) f with
                           | Some w => match improve f w v with Some _ => true | None => false end | None => true end);
    simpl; [| discriminate].
  destruct (find (layer_of m u) f) as [o |].
  - destruct (improve f o v) as [x |]; [| discriminate]. destruct (Nat.eqb x o); intro E; injection E as <-; [left | right; exists x]; reflexivity.
  - intro E; injection E as <-. right. exists v. reflexivity.
Qed.


(* A tell decided: refused, nothing new, or a value to put in the layer. *)
Definition told_decision m u f v : option (option nat) :=
  let fits := match held_in improve m (upto_round m (chain m u)) f with
              | Some w => match improve f w v with Some _ => true | None => false end
              | None => true end in
  if negb fits then None else
  match find (layer_of m u) f with
  | None => Some (Some v)
  | Some o => match improve f o v with
              | Some x => Some (if Nat.eqb x o then None else Some x)
              | None => None
              end
  end.

Lemma told_in_decision m u f v :
  told_in improve shape_of m u f v =
  match told_decision m u f v with None => None | Some None => Some m | Some (Some x) => Some (tell_in m u f x) end.
Proof.
  unfold told_in, told_decision.
  destruct (match held_in improve m (upto_round m (chain m u)) f with
            | Some w => match improve f w v with Some _ => true | None => false end | None => true end); simpl; [| reflexivity].
  destruct (find (layer_of m u) f); [| reflexivity]. destruct (improve f n v); [| reflexivity]. destruct (Nat.eqb n0 n); reflexivity.
Qed.

Lemma told_decision_tell_in_other m u f x f' v' :
  f' <> f -> told_decision (tell_in m u f x) u f' v' = told_decision m u f' v'.
Proof.
  intro Hf. unfold told_decision. rewrite chain_tell_in, upto_round_tell_in, held_in_tell_in_other by assumption.
  rewrite (layer_of_tell_in_other m u f x u f' Hf). reflexivity.
Qed.

Lemma told_decision_alike m m' u f v : machines_alike m m' -> told_decision m u f v = told_decision m' u f v.
Proof.
  intro H. unfold told_decision. rewrite (chain_alike m m' u H), (upto_round_alike m m' _ H), (held_in_alike m m' _ f H),
    (layer_of_alike m m' u f H). reflexivity.
Qed.

Lemma names_tell_in m u f x : names_once m -> names_once (tell_in m u f x).
Proof. intro N. unfold tell_in. destruct (find_group m u); [apply names_set_group |]; assumption. Qed.

Lemma find_app {A} (p : A -> bool) l l' :
  List.find p (l ++ l') = match List.find p l with Some x => Some x | None => List.find p l' end.
Proof. induction l as [| x l IH]; simpl; [reflexivity | destruct (p x); [reflexivity | assumption]]. Qed.

Lemma find_none_intro {A} (p : A -> bool) l : (forall x, In x l -> p x = false) -> List.find p l = None.
Proof. induction l as [| x l IH]; intro H; simpl; [reflexivity |]. rewrite (H x (or_introl eq_refl)). apply IH. intros; apply H; right; assumption. Qed.

Lemma up_to_perm_r {A} (R : A -> A -> Prop) l l' l'' : up_to R l l' -> Permutation l' l'' -> up_to R l l''.
Proof.
  intros [l1 [P F]] P'. destruct (forall2_perm R l1 l' l'' F P') as [a [Pa Fa]].
  exists a. split; [eapply Permutation_trans; eassumption | assumption].
Qed.

(* Group lists with names once are alike where each name finds alike
   groups in both. *)
Lemma up_to_groups_by_find (gs gs' : list group) :
  NoDup (map gid gs) -> NoDup (map gid gs') ->
  (forall g, opt_alike (List.find (fun h => same_path (gid h) g) gs) (List.find (fun h => same_path (gid h) g) gs')) ->
  up_to group_alike gs gs'.
Proof.
  revert gs'. induction gs as [| h gs IH]; intros gs' N N' H.
  - destruct gs' as [| h' gs']; [apply up_to_refl; intros; apply group_alike_refl |].
    specialize (H (gid h')). simpl in H. rewrite same_path_refl in H. contradiction.
  - pose proof (H (gid h)) as Hh. simpl in Hh. rewrite same_path_refl in Hh.
    destruct (List.find (fun y => same_path (gid y) (gid h)) gs') as [h' |] eqn:E; [| contradiction].
    apply find_some in E as [Hin Hg]. apply same_path_true in Hg.
    apply in_split in Hin as [A [B ->]].
    inversion N as [| ? ? Hn N1]; subst.
    rewrite map_app in N'. simpl in N'.
    assert (N2 : NoDup (map gid (A ++ B))) by (rewrite map_app; eapply NoDup_remove_1; eassumption).
    assert (Hout : ~ In (gid h') (map gid (A ++ B))) by (rewrite map_app; eapply NoDup_remove_2; eassumption).
    assert (Hr : up_to group_alike gs (A ++ B)).
    { apply IH; [assumption | assumption |]. intro g. specialize (H g). simpl in H.
      destruct (same_path (gid h) g) eqn:Eg.
      - apply same_path_true in Eg. subst g.
        rewrite !find_none_intro; [exact I | |].
        + intros x Hx. destruct (same_path (gid x) (gid h)) eqn:E; [| reflexivity]. apply same_path_true in E.
          exfalso. apply Hout. rewrite Hg, <- E. apply in_map. assumption.
        + intros x Hx. destruct (same_path (gid x) (gid h)) eqn:E; [| reflexivity]. apply same_path_true in E.
          exfalso. apply Hn. rewrite <- E. apply in_map. assumption.
      - rewrite find_app in H |- *. simpl in H. rewrite Hg, Eg in H. exact H. }
    eapply up_to_perm_r; [apply up_to_cons; [exact Hh | exact Hr] |]. apply Permutation_middle.
Qed.

Lemma alike_by_find m m' :
  names_once m -> names_once m' ->
  Permutation (tasks m) (tasks m') -> Permutation (awaiting m) (awaiting m') -> Permutation (items m) (items m') ->
  up_to aside_alike (aside m) (aside m') -> Permutation (verdicts m) (verdicts m') ->
  (forall g, opt_alike (find_group m g) (find_group m' g)) -> alike m m'.
Proof.
  intros N N' A W I X V G. split; [apply perm_up_to; assumption | split; [apply up_to_groups_by_find; assumption |]].
  repeat split; try apply perm_up_to; assumption.
Qed.

Lemma tasks_tell_in m u f x : tasks (tell_in m u f x) = tasks m.
Proof. unfold tell_in. destruct (find_group m u); reflexivity. Qed.
Lemma awaiting_tell_in m u f x : awaiting (tell_in m u f x) = awaiting m.
Proof. unfold tell_in. destruct (find_group m u); reflexivity. Qed.
Lemma items_tell_in m u f x : items (tell_in m u f x) = items m.
Proof. unfold tell_in. destruct (find_group m u); reflexivity. Qed.
Lemma aside_tell_in m u f x : aside (tell_in m u f x) = aside m.
Proof. unfold tell_in. destruct (find_group m u); reflexivity. Qed.
Lemma verdicts_tell_in m u f x : verdicts (tell_in m u f x) = verdicts m.
Proof. unfold tell_in. destruct (find_group m u); reflexivity. Qed.

(* Two tells of two facts in one group, in either order. *)
Lemma tell_in_swap m m' u f x f' x' :
  f <> f' -> machines_alike m m' ->
  machines_alike (tell_in (tell_in m u f x) u f' x') (tell_in (tell_in m' u f' x') u f x).
Proof.
  intros Hf H. pose proof H as [(A & G & W & I & X & V) [N N']].
  assert (N1 : names_once (tell_in (tell_in m u f x) u f' x')) by (repeat apply names_tell_in; assumption).
  assert (N1' : names_once (tell_in (tell_in m' u f' x') u f x)) by (repeat apply names_tell_in; assumption).
  split; [| split; assumption].
  apply alike_by_find; try assumption; rewrite ?tasks_tell_in, ?awaiting_tell_in, ?items_tell_in, ?aside_tell_in, ?verdicts_tell_in;
    try (apply up_to_eq; assumption); try assumption.
  intro g. rewrite !find_group_tell_in. pose proof (find_group_alike m m' g H) as F.
  destruct (find_group m g) as [h |], (find_group m' g) as [h' |]; simpl in F; try contradiction; [| exact Logic.I].
  simpl. destruct (same_path g u); [| assumption].
  destruct F as (Hg & Hu & Hk & Hm & [He Hfz] & Hl & Hc). unfold group_alike, told_group, layer_alike; simpl.
  repeat split; try assumption; try apply Hc.
  intro z. destruct (Nat.eqb z f') eqn:E1, (Nat.eqb z f) eqn:E2; try reflexivity; try apply Hl.
  apply Nat.eqb_eq in E1, E2. subst. contradiction.
Qed.

(* ------------------------------------------------------------ joining a layer *)

Definition join_step u (e : nat * nat) (acc : machine + (nat * nat)) :=
  match acc with
  | inr x => inr x
  | inl m' => let '(f, v) := e in match told_in improve shape_of m' u f v with Some m'' => inl m'' | None => inr (f, v) end
  end.
Definition joins m u xs := fold_right (join_step u) (inl m) xs.

Lemma join_into_joins m u l : join_into improve shape_of m u l = joins m u (rev (view_layer l)).
Proof. reflexivity. Qed.

Definition joined_alike (a b : machine + (nat * nat)) :=
  match a, b with inl x, inl y => machines_alike x y | inr _, inr _ => True | _, _ => False end.

Lemma join_step_alike u e a b : joined_alike a b -> joined_alike (join_step u e a) (join_step u e b).
Proof.
  destruct a as [x |], b as [y |]; simpl; try tauto. destruct e as [f v]. intro H.
  pose proof (told_in_alike x y u f v H) as T.
  destruct (told_in improve shape_of x u f v), (told_in improve shape_of y u f v); simpl in T; try contradiction; simpl; auto.
Qed.

Lemma joins_same m m' u xs : machines_alike m m' -> joined_alike (joins m u xs) (joins m' u xs).
Proof. intro H. induction xs as [| e xs IH]; simpl; [assumption | apply join_step_alike; assumption]. Qed.

Lemma machines_alike_names m m' : machines_alike m m' -> names_once m /\ names_once m'.
Proof. intros [_ N]. exact N. Qed.

Lemma machines_alike_tell m m' u f x : machines_alike m m' -> machines_alike (tell_in m u f x) (tell_in m' u f x).
Proof. apply tell_in_alike. Qed.

(* Two tells of two facts, in either order, from alike machines. *)
Lemma join_step_swap u a b x y :
  fst a <> fst b -> machines_alike x y ->
  joined_alike (join_step u a (join_step u b (inl x))) (join_step u b (join_step u a (inl y))).
Proof.
  destruct a as [fa va], b as [fb vb]. simpl. intros Hf H.
  assert (Ea : told_decision y u fa va = told_decision x u fa va) by (symmetry; apply told_decision_alike; assumption).
  assert (Eb : told_decision y u fb vb = told_decision x u fb vb) by (symmetry; apply told_decision_alike; assumption).
  rewrite (told_in_decision x u fb vb), (told_in_decision y u fa va), Ea.
  destruct (told_decision x u fb vb) as [[xb |] |] eqn:Db, (told_decision x u fa va) as [[xa |] |] eqn:Da; simpl;
    rewrite ?told_in_decision, ?told_decision_tell_in_other by congruence;
    rewrite ?Da, ?Db, ?Ea, ?Eb; simpl; try exact Logic.I.
  all: try (apply tell_in_swap; [congruence | assumption]).
  all: try (apply machines_alike_tell; assumption).
  all: try assumption.
Qed.

Lemma joined_alike_trans a b c : joined_alike a b -> joined_alike b c -> joined_alike a c.
Proof.
  destruct a, b, c; simpl; try tauto. intros [H1 [N1 N2]] [H2 [N3 N4]].
  split; [eapply (proj2 (proj2 (alike_equiv whole cells_of shape_of rule declare))); eassumption | split; assumption].
Qed.

Lemma machines_alike_refl m : names_once m -> machines_alike m m.
Proof. intro N. split; [apply (proj1 (alike_equiv whole cells_of shape_of rule declare)) | split; assumption]. Qed.

Lemma joins_perm xs ys : Permutation xs ys -> NoDup (map fst xs) ->
  forall m m' u, machines_alike m m' -> joined_alike (joins m u xs) (joins m' u ys).
Proof.
  induction 1 as [| e xs ys P IH | a b xs | xs ys zs P1 IH1 P2 IH2]; intros N m m' u H; simpl.
  - assumption.
  - apply join_step_alike. apply IH; [inversion N; assumption | assumption].
  - inversion N as [| ? ? Hb N1]; subst. inversion N1 as [| ? ? Ha N2]; subst.
    pose proof (joins_same m m' u xs H) as J.
    destruct (joins m u xs) as [x |], (joins m' u xs) as [y |]; simpl in J; try contradiction; [| simpl; exact Logic.I].
    apply join_step_swap; [| assumption]. intro E. apply Hb. left. symmetry. assumption.
  - eapply joined_alike_trans; [apply IH1; eassumption |]. apply IH2.
    + apply (Permutation_NoDup (Permutation_map fst P1)). assumption.
    + apply machines_alike_refl. exact (proj2 (machines_alike_names m m' H)).
Qed.

(* What a layer holds, each fact once: its latest value. *)
Definition keys (l : list (nat * nat)) := map fst l.

Lemma view_step_inv (l acc : list (nat * nat)) :
  NoDup (keys acc) ->
  NoDup (keys (fold_left (fun acc e => if existsb (fun x => Nat.eqb (fst x) (fst e)) acc then acc else acc ++ [e]) l acc)) /\
  (forall f v, In (f, v) (fold_left (fun acc e => if existsb (fun x => Nat.eqb (fst x) (fst e)) acc then acc else acc ++ [e]) l acc) <->
               In (f, v) acc \/ (~ In f (keys acc) /\ find l f = Some v)).
Proof.
  revert acc. induction l as [| [f0 v0] l IH]; intros acc N; simpl.
  - split; [assumption |]. intros f v. split; [left; assumption | intros [H | [_ H]]; [assumption | discriminate]].
  - destruct (existsb (fun x => Nat.eqb (fst x) f0) acc) eqn:E.
    + destruct (IH acc N) as [N' M]. split; [assumption |]. intros f v. rewrite M.
      apply existsb_exists in E as [[f1 v1] [Hin Ef]]. simpl in Ef. apply Nat.eqb_eq in Ef. subst f1.
      destruct (Nat.eqb f f0) eqn:Eff.
      * apply Nat.eqb_eq in Eff. subst. split; [intros [H | [Hn _]]; [left; assumption | exfalso; apply Hn; apply (in_map fst) in Hin; assumption] |].
        intros [H | [Hn _]]; [left; assumption | exfalso; apply Hn; apply (in_map fst) in Hin; assumption].
      * tauto.
    + assert (Nf : ~ In f0 (keys acc)).
      { intro Hin. apply in_map_iff in Hin as [[f1 v1] [Ef Hin]]. simpl in Ef.
        assert (existsb (fun x => Nat.eqb (fst x) f0) acc = true) by (apply existsb_exists; exists (f1, v1); split; [assumption | simpl; rewrite Ef; apply Nat.eqb_refl]).
        congruence. }
      assert (N1 : NoDup (keys (acc ++ [(f0, v0)]))).
      { unfold keys. rewrite map_app. simpl. apply NoDup_app; [assumption | repeat constructor; auto |].
        intros x Hx Hy. destruct Hy as [<- | []]. contradiction. }
      destruct (IH _ N1) as [N' M]. split; [assumption |]. intros f v. rewrite M.
      unfold keys. rewrite map_app, in_app_iff. simpl. rewrite in_app_iff. simpl.
      destruct (Nat.eqb f f0) eqn:Eff.
      * apply Nat.eqb_eq in Eff. subst. split.
        -- intros [[H | [H | []]] | [Hn _]]; [left; assumption | right; injection H as ->; auto | exfalso; apply Hn; right; left; reflexivity].
        -- intros [H | [_ H]]; [left; left; assumption | injection H as ->; left; right; left; reflexivity].
      * split.
        -- intros [[H | [H | []]] | [Hn H]]; [left; assumption | injection H as -> ->; rewrite Nat.eqb_refl in Eff; discriminate |].
           right. split; [intro; apply Hn; left; assumption | assumption].
        -- intros [H | [Hn H]]; [left; left; assumption | right; split; [| assumption]].
           intros [H1 | [H1 | []]]; [contradiction | subst; rewrite Nat.eqb_refl in Eff; discriminate].
Qed.

Lemma view_layer_spec l :
  NoDup (keys (view_layer l)) /\ (forall f v, In (f, v) (view_layer l) <-> find l f = Some v).
Proof.
  destruct (view_step_inv l [] (NoDup_nil _)) as [N M]. unfold view_layer. split; [assumption |].
  intros f v. rewrite M. simpl. tauto.
Qed.

Lemma nodup_keys_pairs (l : list (nat * nat)) : NoDup (keys l) -> NoDup l.
Proof.
  induction l as [| [f v] l IH]; intro N; constructor; inversion N; subst; [| auto].
  intro Hin. apply H1. apply (in_map fst) in Hin. assumption.
Qed.

Lemma view_layer_perm l l' : (forall f, find l f = find l' f) -> Permutation (rev (view_layer l)) (rev (view_layer l')).
Proof.
  intro E. destruct (view_layer_spec l) as [N M], (view_layer_spec l') as [N' M'].
  eapply Permutation_trans; [apply Permutation_sym, Permutation_rev |].
  eapply Permutation_trans; [| apply Permutation_rev].
  apply NoDup_Permutation; [apply nodup_keys_pairs; assumption | apply nodup_keys_pairs; assumption |].
  intros [f v]. rewrite M, M', E. reflexivity.
Qed.

Lemma join_into_alike m m' u l l' :
  machines_alike m m' -> (forall f, find l f = find l' f) ->
  joined_alike (join_into improve shape_of m u l) (join_into improve shape_of m' u l').
Proof.
  intros H E. rewrite !join_into_joins. apply joins_perm; [apply view_layer_perm; assumption | | assumption].
  unfold keys. rewrite map_rev. apply NoDup_rev. apply view_layer_spec.
Qed.

Lemma nodup_filter_one {A} (key : A -> list nat) g l :
  NoDup (map key l) -> length (filter (fun e => same_path (key e) g) l) <= 1.
Proof.
  induction l as [| x l IH]; intro N; simpl; [lia |]. inversion N as [| ? ? Hx N1]; subst.
  destruct (same_path (key x) g) eqn:E; simpl; [| apply IH; assumption].
  rewrite (filter_none _ l); [simpl; lia |]. intros y Hy. destruct (same_path (key y) g) eqn:E2; [| reflexivity].
  apply same_path_true in E, E2. exfalso. apply Hx. rewrite E, <- E2. apply in_map. assumption.
Qed.

(* What dropping a group asks of a machine. *)
Definition ready (m : machine) := waiters_once m /\ asides_once m /\ asides_fresh m.

Lemma drop_alike m m' g w w' :
  machines_alike m m' -> ready m -> (w = None <-> w' = None) -> alike (drop m g w) (drop m' g w').
Proof.
  intros H (Wo & Xo & Fr) Hw. unfold drop. apply ended_alike; try assumption; apply nodup_filter_one; assumption.
Qed.

Lemma conflict_alike m m' g why why' : machines_alike m m' -> ready m -> alike (conflict m g why) (conflict m' g why').
Proof.
  intros H R. unfold conflict. rewrite (attempt_of_alike m m' g H). apply drop_alike; try assumption. split; discriminate.
Qed.

Lemma joins_parts m u xs m1 :
  joins m u xs = inl m1 ->
  tasks m1 = tasks m /\ awaiting m1 = awaiting m /\ items m1 = items m /\ aside m1 = aside m /\ verdicts m1 = verdicts m /\
  (names_once m -> names_once m1).
Proof.
  revert m1. induction xs as [| [f v] xs IH]; intros m1 E; simpl in E.
  - injection E as <-. repeat split; auto.
  - destruct (joins m u xs) as [m0 |] eqn:E0; [| discriminate]. simpl in E.
    destruct (told_in improve shape_of m0 u f v) as [m2 |] eqn:T; [| discriminate]. injection E as <-.
    destruct (IH m0 eq_refl) as (A & B & C & D & F & G).
    destruct (told_in_shape m0 u f v m2 T) as [-> | [x ->]]; [repeat split; assumption |].
    rewrite tasks_tell_in, awaiting_tell_in, items_tell_in, aside_tell_in, verdicts_tell_in. repeat split; try assumption.
    intro N. apply names_tell_in, G, N.
Qed.

Lemma awaiting_set_group m h : awaiting (set_group m h) = awaiting m.
Proof. reflexivity. Qed.

Lemma filter_map_keys (g : list nat) (l : list waiter) (f : waiter -> waiter) :
  (forall e, fst (fst (f e)) = fst (fst e)) ->
  length (filter (fun e => same_path (fst (fst e)) g) (map f l)) = length (filter (fun e => same_path (fst (fst e)) g) l).
Proof. intro Hf. induction l as [| e l IH]; simpl; [reflexivity |]. rewrite Hf. destruct (same_path _ g); simpl; congruence. Qed.

Lemma keep_alike m m' g v : machines_alike m m' -> ready m -> alike (keep improve shape_of m g v) (keep improve shape_of m' g v).
Proof.
  intros H R. pose proof R as (Wo & Xo & Fr). unfold keep. cbv zeta.
  rewrite <- (up_of_alike m m' g H). set (u := up_of m g).
  pose proof (join_into_alike m m' u (layer_of m g) (layer_of m' g) H (fun f => layer_of_alike m m' g f H)) as J.
  destruct (join_into improve shape_of m u (layer_of m g)) as [m1 | [f w]] eqn:E1,
           (join_into improve shape_of m' u (layer_of m' g)) as [m1' | [f' w']] eqn:E1'; simpl in J; try contradiction.
  - rewrite join_into_joins in E1. destruct (joins_parts _ _ _ _ E1) as (_ & Aw & _).
    assert (H2 : machines_alike (match find_group m1 u with
                                 | Some h => set_group m1 (Group (gid h) (up h) (kind h) (layer h) (made_of m g ++ made h) (main h) (ends h) (frozen h))
                                 | None => m1 end)
                                (match find_group m1' u with
                                 | Some h => set_group m1' (Group (gid h) (up h) (kind h) (layer h) (made_of m' g ++ made h) (main h) (ends h) (frozen h))
                                 | None => m1' end)).
    { pose proof (find_group_alike m1 m1' u J) as F.
      destruct (find_group m1 u) as [h |], (find_group m1' u) as [h' |]; simpl in F; try contradiction; [| assumption].
      apply set_group_alike; [assumption |]. destruct F as (Hg & Hu & Hk & Hm & [He Hfz] & Hl & Hc).
      unfold group_alike; simpl. repeat split; try assumption.
      all: intro Hin; apply in_app_iff in Hin; apply in_app_iff;
           destruct Hin as [Hin | Hin]; [left; apply (made_of_alike m m' g _ H); assumption | right; apply Hc; assumption]. }
    set (m2 := match find_group m1 u with Some h => _ | None => m1 end) in *.
    set (m2' := match find_group m1' u with Some h => _ | None => m1' end) in *.
    assert (Aw2 : awaiting m2 = awaiting m1) by (subst m2; destruct (find_group m1 u); reflexivity).
    pose proof (rehomed_alike m2 m2' g u H2) as H3.
    rewrite <- (kind_of_alike m m' g H), <- (ends_of_alike m m' g H).
    apply resume_alike_one.
    + destruct H3 as (A3 & G3 & W3 & I3 & X3 & V3).
      split; [| split; [| split; [| split; [| split]]]]; simpl; try assumption.
      * apply up_to_filter; [| assumption]. intros x y (Hg & _). rewrite Hg. reflexivity.
      * apply up_to_filter; [| assumption]. intros x y Hxy. inversion Hxy; subst. reflexivity.
    + simpl. unfold rehomed. simpl. rewrite filter_map_keys by (intros [[a k] t]; reflexivity).
      rewrite Aw2, Aw. apply nodup_filter_one. assumption.
  - apply conflict_alike; assumption.
Qed.

(* ------------------------------------------------------------ positions *)

Lemma in_combine_seq {A} (l : list A) k i x : In (i, x) (combine (seq k (length l)) l) -> k <= i /\ nth_error l (i - k) = Some x.
Proof.
  revert k. induction l as [| y l IH]; intros k H; simpl in H; [contradiction |].
  destruct H as [E | H]; [injection E as -> ->; rewrite Nat.sub_diag; split; [lia | reflexivity] |].
  destruct (IH (S k) H) as [Hk Hn]. split; [lia |]. replace (i - k) with (S (i - S k)) by lia. assumption.
Qed.

Lemma in_indexed {A} (l : list A) i x : In (i, x) (indexed l) -> nth_error l i = Some x.
Proof. intro H. apply in_combine_seq in H as [_ H]. rewrite Nat.sub_0_r in H. assumption. Qed.

Lemma nth_in_combine_seq {A} (l : list A) k i x : nth_error l i = Some x -> In (k + i, x) (combine (seq k (length l)) l).
Proof.
  revert k i. induction l as [| y l IH]; intros k [| i] H; simpl in *; try discriminate.
  - injection H as ->. left. f_equal. lia.
  - right. replace (k + S i) with (S k + i) by lia. apply IH. assumption.
Qed.

Lemma nth_in_indexed {A} (l : list A) i x : nth_error l i = Some x -> In (i, x) (indexed l).
Proof. intro H. apply (nth_in_combine_seq l 0 i x H). Qed.

Lemma existsb_combine_past {A} (P : A -> bool) l k i :
  i < k -> existsb (fun e => negb (Nat.eqb (fst e) i) && P (snd e)) (combine (seq k (length l)) l) = existsb P l.
Proof.
  revert k. induction l as [| x l IH]; intros k Hk; simpl; [reflexivity |].
  assert (E : Nat.eqb k i = false) by (apply Nat.eqb_neq; lia). rewrite E, IH by lia. reflexivity.
Qed.

Lemma existsb_other_from {A} (P : A -> bool) l k i :
  k <= i -> existsb (fun e => negb (Nat.eqb (fst e) i) && P (snd e)) (combine (seq k (length l)) l) =
            existsb P (firstn (i - k) l ++ skipn (S (i - k)) l).
Proof.
  revert k. induction l as [| x l IH]; intros k Hk; [destruct (i - k); reflexivity |].
  simpl. destruct (Nat.eq_dec k i) as [-> | Hne].
  - rewrite Nat.eqb_refl, Nat.sub_diag. simpl. apply existsb_combine_past. lia.
  - assert (E : Nat.eqb k i = false) by (apply Nat.eqb_neq; assumption). rewrite E. simpl.
    rewrite IH by lia. replace (i - k) with (S (i - S k)) by lia. reflexivity.
Qed.

Lemma existsb_other_index {A} (P : A -> bool) l i :
  existsb (fun e => negb (Nat.eqb (fst e) i) && P (snd e)) (indexed l) = existsb P (without i l).
Proof. unfold indexed, without. rewrite existsb_other_from by lia. rewrite Nat.sub_0_r. reflexivity. Qed.

(* ------------------------------------------------------------ the least *)

Lemma earlier_place_irrefl p : earlier_place p p = false.
Proof. induction p as [| h p IH]; simpl; [reflexivity |]. rewrite Nat.ltb_irrefl, Nat.eqb_refl, IH. reflexivity. Qed.

Lemma earlier_place_asym p q : earlier_place p q = true -> earlier_place q p = false.
Proof.
  revert q. induction p as [| h p IH]; intros [| h' q]; simpl; try discriminate; [reflexivity |].
  intro H. apply orb_true_iff in H as [H | H].
  - apply Nat.ltb_lt in H. apply orb_false_iff. split; [apply Nat.ltb_ge; lia |].
    apply andb_false_iff. left. apply Nat.eqb_neq. lia.
  - apply andb_prop in H as [E H]. apply Nat.eqb_eq in E. subst. rewrite Nat.ltb_irrefl, Nat.eqb_refl. simpl. apply IH. assumption.
Qed.

Lemma earlier_place_total p q : p <> q -> earlier_place p q = true \/ earlier_place q p = true.
Proof.
  revert q. induction p as [| h p IH]; intros [| h' q] Hne; simpl; auto; try (exfalso; apply Hne; reflexivity).
  destruct (Nat.lt_trichotomy h h') as [Hl | [-> | Hl]].
  - left. apply orb_true_iff. left. apply Nat.ltb_lt. assumption.
  - rewrite Nat.ltb_irrefl, Nat.eqb_refl. simpl. apply IH. intro E. apply Hne. congruence.
  - right. apply orb_true_iff. left. apply Nat.ltb_lt. assumption.
Qed.

Lemma earlier_place_trans p q r : earlier_place p q = true -> earlier_place q r = true -> earlier_place p r = true.
Proof.
  revert q r. induction p as [| h p IH]; intros [| h' q] [| h'' r]; simpl; try discriminate; auto.
  intros H1 H2. apply orb_true_iff in H1, H2. apply orb_true_iff.
  destruct H1 as [H1 | H1], H2 as [H2 | H2].
  - left. apply Nat.ltb_lt in H1, H2. apply Nat.ltb_lt. lia.
  - left. apply Nat.ltb_lt in H1. apply andb_prop in H2 as [E _]. apply Nat.eqb_eq in E. apply Nat.ltb_lt. lia.
  - left. apply Nat.ltb_lt in H2. apply andb_prop in H1 as [E _]. apply Nat.eqb_eq in E. apply Nat.ltb_lt. lia.
  - right. apply andb_prop in H1 as [E1 H1], H2 as [E2 H2]. apply Nat.eqb_eq in E1, E2. subst.
    rewrite Nat.eqb_refl. simpl. eapply IH; eassumption.
Qed.

(* A strict total order on keys. *)
Record strict (K : Type) (lt : K -> K -> bool) : Prop := Strict {
  st_asym : forall a b, lt a b = true -> lt b a = false;
  st_total : forall a b, a <> b -> lt a b = true \/ lt b a = true;
  st_trans : forall a b c, lt a b = true -> lt b c = true -> lt a c = true }.

Lemma earlier_strict : strict (list nat) earlier.
Proof.
  unfold earlier. constructor.
  - intros a b. apply earlier_place_asym.
  - intros a b H. apply earlier_place_total. intro E. apply H. rewrite <- (rev_involutive a), <- (rev_involutive b), E. reflexivity.
  - intros a b c. apply earlier_place_trans.
Qed.

Section Least.
Variable A K : Type.
Variable key : A -> K.
Variable ltk : K -> K -> bool.
Hypothesis S : strict K ltk.
Hypothesis key_dec : forall a b : K, {a = b} + {a <> b}.

Definition least_step (acc : option A) (x : A) :=
  match acc with Some y => if ltk (key x) (key y) then Some x else acc | None => Some x end.

Lemma step_low acc z w :
  least_step acc z = Some w ->
  (forall y, (acc = Some y \/ y = z) -> key y <> key w -> ltk (key w) (key y) = true) /\ (acc = Some w \/ w = z).
Proof.
  destruct S as [Asym Tot Tr]. unfold least_step. destruct acc as [y0 |].
  - destruct (ltk (key z) (key y0)) eqn:E; intro H; injection H as Hw; subst w.
    + split; [| right; reflexivity]. intros y [Ey | Ey] Hk; [injection Ey as Ey; subst y; assumption | subst y; contradiction].
    + split; [| left; reflexivity]. intros y [Ey | Ey] Hk; [injection Ey as Ey; subst y; contradiction | subst y].
      destruct (Tot (key z) (key y0) Hk) as [H | H]; [congruence | assumption].
  - intro H; injection H as Hw; subst w. split; [| right; reflexivity].
    intros y [Ey | Ey] Hk; [discriminate | subst y; contradiction].
Qed.

Lemma low_through (w x : A) (P Q : A -> Prop) :
  (forall y, (Some w = Some y \/ Q y) -> key y <> key x -> ltk (key x) (key y) = true) ->
  (forall y, P y -> key y <> key w -> ltk (key w) (key y) = true) ->
  forall y, P y -> key y <> key x -> ltk (key x) (key y) = true.
Proof.
  destruct S as [Asym Tot Tr]. intros Low SLow y Hy Hk.
  destruct (key_dec (key y) (key w)) as [Eyw | Nyw].
  - rewrite Eyw. apply Low; [left; reflexivity | congruence].
  - destruct (key_dec (key w) (key x)) as [Ewx | Nwx].
    + rewrite <- Ewx. apply SLow; assumption.
    + eapply Tr; [apply Low; [left; reflexivity | congruence] | apply SLow; assumption].
Qed.

Lemma least_low l acc x :
  fold_left least_step l acc = Some x ->
  (forall y, (acc = Some y \/ In y l) -> key y <> key x -> ltk (key x) (key y) = true) /\ (acc = Some x \/ In x l).
Proof.
  destruct S as [Asym Tot Tr].
  revert acc. induction l as [| z l IH]; intros acc H; simpl in H.
  - subst. split; [intros y [E | []] Hk; injection E as ->; contradiction | left; reflexivity].
  - destruct (least_step acc z) as [w |] eqn:Ew.
    2: { exfalso. unfold least_step in Ew. destruct acc; [destruct (ltk _ _); discriminate | discriminate]. }
    destruct (IH _ H) as [Low Mem]. destruct (step_low acc z w Ew) as [SLow SMem]. split.
    + intros y Hy Hk. destruct Hy as [Hy | [Hy | Hy]].
      * apply (low_through w x (fun y => acc = Some y \/ y = z) (fun y => In y l)); auto.
      * apply (low_through w x (fun y => acc = Some y \/ y = z) (fun y => In y l)); auto.
      * apply Low; [right |]; assumption.
    + destruct Mem as [Mem | Mem]; [| right; right; assumption].
      injection Mem as ->. destruct SMem as [SMem | SMem]; [left; assumption | right; left; symmetry; assumption].
Qed.

Lemma least_none l acc : fold_left least_step l acc = None -> acc = None /\ l = [].
Proof.
  revert acc. induction l as [| z l IH]; intros acc H; simpl in H; [split; [assumption | reflexivity] |].
  destruct (IH _ H) as [E _]. unfold least_step in E. destruct acc; [destruct (ltk _ _); discriminate | discriminate].
Qed.

Lemma key_inj (l : list A) x y : NoDup (map key l) -> In x l -> In y l -> key x = key y -> x = y.
Proof.
  induction l as [| z l IH]; intros N Hx Hy E; [contradiction |]. inversion N as [| ? ? Hz N1]; subst.
  destruct Hx as [<- | Hx], Hy as [<- | Hy]; [reflexivity | | | apply IH; assumption].
  - exfalso. apply Hz. rewrite E. apply in_map. assumption.
  - exfalso. apply Hz. rewrite <- E. apply in_map. assumption.
Qed.

(* Over a list and a permutation of it, keyed once, the least is one. *)
Lemma least_perm l l' : Permutation l l' -> NoDup (map key l) -> fold_left least_step l None = fold_left least_step l' None.
Proof.
  intros P N. destruct S as [Asym Tot Tr].
  destruct (fold_left least_step l None) as [x |] eqn:E, (fold_left least_step l' None) as [x' |] eqn:E'.
  - destruct (least_low l None x E) as [Low [D | Mx]]; [discriminate |].
    destruct (least_low l' None x' E') as [Low' [D' | Mx']]; [discriminate |].
    assert (Hx' : In x' l) by (apply Permutation_in with l'; [apply Permutation_sym |]; assumption).
    assert (Hx : In x l') by (apply Permutation_in with l; assumption).
    destruct (key_dec (key x) (key x')) as [Ek | Nk].
    + f_equal. apply (key_inj l); assumption.
    + exfalso. pose proof (Low x' (or_intror Hx') (fun e => Nk (eq_sym e))) as L1.
      pose proof (Low' x (or_intror Hx) Nk) as L2. rewrite (Asym _ _ L1) in L2. discriminate.
  - apply least_none in E' as [_ ->]. apply Permutation_sym, Permutation_nil in P. subst. discriminate.
  - apply least_none in E as [_ ->]. apply Permutation_nil in P. subst. discriminate.
  - reflexivity.
Qed.

End Least.

(* ------------------------------------------------------------ a task's step *)

Definition ostep_alike (o o' : option machine) :=
  match o, o' with Some x, Some x' => alike x x' | None, None => True | _, _ => False end.

Lemma ready_same m m' : awaiting m' = awaiting m -> aside m' = aside m -> ready m -> ready m'.
Proof. intros Ew Ex (Wo & Xo & Fr). unfold ready, waiters_once, asides_once, asides_fresh. rewrite Ew, Ex. auto. Qed.

Lemma machines_alike_set_group m m' h h' : machines_alike m m' -> group_alike h h' -> machines_alike (set_group m h) (set_group m' h').
Proof. apply set_group_alike. Qed.

Lemma machines_alike_verdicts m m' e :
  machines_alike m m' -> machines_alike (with_verdicts m (e :: verdicts m)) (with_verdicts m' (e :: verdicts m')).
Proof.
  intros [H N]. split; [apply alike_verdicts; [assumption | apply up_to_cons; [reflexivity | apply H]] | exact N].
Qed.

Lemma alike_items m m' its its' : alike m m' -> up_to eq its its' -> alike (with_items m its) (with_items m' its').
Proof. intros (A & G & W & I & X & V) Hi. split; [| split; [| split; [| split; [| split]]]]; assumption. Qed.

Lemma back_to_alike m m' i i' t r :
  machines_alike m m' -> ready m -> nth_error (tasks m) i = Some t -> nth_error (tasks m') i' = Some t ->
  alike (back_to improve declare m i t r) (back_to improve declare m' i' t r).
Proof.
  intros H R Hi Hi'. pose proof (machines_alike_replace m m' i i' t [] H Hi Hi') as H0.
  unfold back_to. destruct (stack t) as [| fr rest].
  - exact (proj1 H0).
  - destruct fr as [k q sc fo op pl st | g | q a | b].
    + destruct q; exact (proj1 (machines_alike_replace m m' i i' t _ H Hi Hi')).
    + pose proof (find_group_alike m m' g H) as F.
      destruct (find_group m g) as [h |], (find_group m' g) as [h' |]; simpl in F; try contradiction; [| exact (proj1 H0)].
      assert (Hh : group_alike (Group (gid h) (up h) (kind h) (layer h) (made h) (Some r) (place_of t) (frozen h))
                               (Group (gid h') (up h') (kind h') (layer h') (made h') (Some r) (place_of t) (frozen h'))).
      { destruct F as (Hg & Hu & Hk & Hm & [He Hfz] & Hl & Hc). unfold group_alike; simpl. repeat split; first [reflexivity | assumption | apply Hc]. }
      pose proof (machines_alike_set_group _ _ _ _ H0 Hh) as H1.
      assert (Ek : kind h = kind h') by apply F. unfold round_kept; simpl. rewrite Ek in H1 |- *.
      destruct r as [v | d]; [| exact (proj1 H1)].
      destruct (match kind h' with Round q _ x _ => match join_of (declare q) x v with Some y => Nat.eqb y x | None => false end | _ => false end);
        [| exact (proj1 H1)].
      apply keep_alike; [assumption |]. apply (ready_same m); [reflexivity | reflexivity | assumption].
    + destruct (agrees declare q a r); [exact (proj1 H0) |]. apply conflict_alike; assumption.
    + apply keep_alike; [apply machines_alike_verdicts; assumption |].
      apply (ready_same m); [reflexivity | reflexivity | assumption].
Qed.

Lemma alike_cons_task_group_waiter m m' t h e :
  alike m m' ->
  alike (Machine (t :: tasks m) (h :: groups m) (e :: awaiting m) (items m) (aside m) (verdicts m) (said m) (steps m))
        (Machine (t :: tasks m') (h :: groups m') (e :: awaiting m') (items m') (aside m') (verdicts m') (said m') (steps m')).
Proof.
  intros (A & G & W & I & X & V). split; [| split; [| split; [| split; [| split]]]]; simpl; try assumption;
    apply up_to_cons; try reflexivity; try apply group_alike_refl; assumption.
Qed.

Lemma enter_rule_alike m m' i i' t q us k :
  machines_alike m m' -> nth_error (tasks m) i = Some t -> nth_error (tasks m') i' = Some t ->
  alike (enter_rule rule declare m i t q us k) (enter_rule rule declare m' i' t q us k).
Proof.
  intros H Hi Hi'. pose proof (fun ts => proj1 (machines_alike_replace m m' i i' t ts H Hi Hi')) as Hr.
  unfold enter_rule. destruct (view_of (scope_of t) us) as [v |]; [| apply Hr].
  destruct (find (open_of t) (key_of q v)) as [[a |] |]; try apply Hr.
  destruct (assumed (declare q)); [| apply Hr].
  apply alike_cons_task_group_waiter. apply Hr.
Qed.

Lemma attempted_frame_alike m m' i i' t body k kd :
  machines_alike m m' -> nth_error (tasks m) i = Some t -> nth_error (tasks m') i' = Some t -> kd <> Trial ->
  alike (attempted m i t body k kd) (attempted m' i' t body k kd).
Proof.
  intros H Hi Hi' Hk. unfold attempted. cbv zeta.
  destruct kd; try (apply alike_cons_task_group_waiter; exact (proj1 (machines_alike_replace m m' i i' t [] H Hi Hi'))).
  contradiction.
Qed.

Lemma tasks_told_in m u f v m1 : told_in improve shape_of m u f v = Some m1 -> tasks m1 = tasks m.
Proof. intro T. destruct (told_in_shape m u f v m1 T) as [-> | [x ->]]; [reflexivity | apply tasks_tell_in]. Qed.

Lemma awaiting_told_in m u f v m1 : told_in improve shape_of m u f v = Some m1 -> awaiting m1 = awaiting m /\ aside m1 = aside m.
Proof. intro T. destruct (told_in_shape m u f v m1 T) as [-> | [x ->]]; [auto | rewrite awaiting_tell_in, aside_tell_in; auto]. Qed.

Lemma other_tasks_alike m m' i i' t (P P' : task -> bool) :
  alike m m' -> nth_error (tasks m) i = Some t -> nth_error (tasks m') i' = Some t -> (forall u, P u = P' u) ->
  existsb (fun e => negb (Nat.eqb (fst e) i) && P (snd e)) (indexed (tasks m)) =
  existsb (fun e => negb (Nat.eqb (fst e) i') && P' (snd e)) (indexed (tasks m')).
Proof.
  intros H Hi Hi' HP. rewrite !existsb_other_index. rewrite (existsb_ext_in P' P) by (intros; symmetry; apply HP).
  apply existsb_perm. eapply without_alike; [apply up_to_eq, H | eassumption | eassumption].
Qed.

Theorem step_task_alike m m' i i' t :
  machines_alike m m' -> ready m -> nth_error (tasks m) i = Some t -> nth_error (tasks m') i' = Some t ->
  ostep_alike (step_task improve final cells_of shape_of rule declare m i t) (step_task improve final cells_of shape_of rule declare m' i' t).
Proof.
  intros H R Hi Hi'. pose proof (fun ts => proj1 (machines_alike_replace m m' i i' t ts H Hi Hi')) as Hr.
  unfold step_task. set (g := group_of t). destruct (prog_of t) as [r | q k | f v k | q us a k | p body k | body k] eqn:Ep.
  - (* Ret *)
    assert (Hb : alike (back_to improve declare m i t r) (back_to improve declare m' i' t r)) by (apply back_to_alike; assumption).
    destruct (stack t) as [| [] [|]]; simpl; try exact Hb.
    all: try (destruct (same_path g _); [exact Hb | exact Logic.I]).
    rewrite (other_tasks_alike m m' i i' t (fun u => within m (group_of u) g) (fun u => within m' (group_of u) g) (proj1 H) Hi Hi')
      by (intro; apply within_alike; assumption).
    rewrite (existsb_groups_alike m m' (fun h => strictly m (gid h) g) (fun h => strictly m' (gid h) g) H)
      by (intros h h' (Hg & _); rewrite Hg; apply strictly_alike; assumption).
    rewrite (existsb_ext_in (fun e => within m (fst (fst e)) g) (fun e => within m' (fst (fst e)) g))
      by (intros; apply within_alike; assumption).
    rewrite (existsb_perm _ (items m) (items m')) by (apply up_to_eq, H).
    rewrite (up_of_alike m m' g H).
    destruct (_ || _ || _ || _); simpl; [exact Logic.I | exact Hb].
  - (* Ask *)
    destruct q as [f v | f | q us | | l | l | l | c | kd]; simpl; try (apply Hr).
    + rewrite (seen_alike m m' t (fact_code f) H). destruct (seen improve m' t (fact_code f)); [| exact Logic.I].
      destruct (at_least improve (fact_code f) v n); [apply Hr | exact Logic.I].
    + rewrite (seen_alike m m' t (fact_code f) H). destruct (seen improve m' t (fact_code f)); [| exact Logic.I].
      destruct (final (fact_code f) n); [apply Hr | exact Logic.I].
    + destruct (_ && _); [apply Hr | apply enter_rule_alike; assumption].
    + pose proof (find_group_alike m m' g H) as F.
      destruct kd; [| apply Hr].
      destruct (find_group m g) as [h |], (find_group m' g) as [h' |]; simpl in F; try contradiction; [| apply Hr].
      assert (Hh : group_alike (Group (gid h) (up h) (kind h) (layer h) (cell_name Hole (map fst (open_of t)) (place_of t) :: made h) (main h) (ends h) (frozen h))
                               (Group (gid h') (up h') (kind h') (layer h') (cell_name Hole (map fst (open_of t)) (place_of t) :: made h') (main h') (ends h') (frozen h'))).
      { destruct F as (Hg & Hu & Hk & Hm & [He Hfz] & Hl & Hc). unfold group_alike; simpl. repeat split; try assumption;
          intros [E | Hin]; [left; assumption | right; apply Hc; assumption | left; assumption | right; apply Hc; assumption]. }
      exact (proj1 (machines_alike_replace _ _ i i' t _ (machines_alike_set_group m m' _ _ H Hh) Hi Hi')).
  - (* Tell *)
    assert (Hf : alike (conflict m g (Clash (fact_code f) v)) (conflict m' g (Clash (fact_code f) v))) by (apply conflict_alike; assumption).
    destruct (holds_no_hole cells_of f v); simpl; [| exact Hf].
    rewrite (made_here_alike m m' g (fact_code f) H).
    destruct (made_here m' g (fact_code f)).
    + pose proof (told_in_alike m m' g (fact_code f) v H) as T.
      destruct (told_in improve shape_of m g (fact_code f) v) as [m1 |] eqn:E1, (told_in improve shape_of m' g (fact_code f) v) as [m1' |] eqn:E1';
        simpl in T; try contradiction; [| exact Hf].
      apply (machines_alike_replace m1 m1' i i' t _ T); [rewrite (tasks_told_in _ _ _ _ _ E1) | rewrite (tasks_told_in _ _ _ _ _ E1')]; assumption.
    + rewrite (is_block_alike m m' _ H), (frame_of_alike m m' g H), (held_alike m m' g _ H), (made_around_alike m m' g _ H).
      destruct (_ || _); [exact Hf |]. destruct (negb (made_around m' g (fact_code f))); [exact Logic.I |].
      destruct (held improve m' g (fact_code f)); [| exact Logic.I].
      destruct (improve (fact_code f) n v); [| exact Hf]. destruct (Nat.eqb n0 n); [apply Hr | exact Logic.I].
  - (* Check *)
    destruct (Nat.eqb (stage (declare q)) 0); [apply Hr |].
    apply alike_items; [apply Hr | apply up_to_cons; [reflexivity | apply Hr]].
  - (* Put *)
    destruct (entered_put t p) as [[sc' fo'] |]; apply Hr.
  - (* Attempt *)
    destruct (Nat.ltb 0 (stage_of t)); [exact Logic.I |].
    rewrite (is_block_alike m m' _ H), (frame_of_alike m m' g H).
    apply attempted_frame_alike; try assumption. destruct (_ && _ && _); discriminate.
Qed.

(* ------------------------------------------------------------ stability *)

Lemma forallb_indexed_iff {A} (P : nat * A -> bool) l :
  forallb P (indexed l) = true <-> forall i x, nth_error l i = Some x -> P (i, x) = true.
Proof.
  rewrite forallb_forall. split.
  - intros H i x E. apply H. apply nth_in_indexed. assumption.
  - intros H [i x] Hin. apply H. apply in_indexed. assumption.
Qed.

Lemma forallb_indexed_alike {A} (P P' : nat -> A -> bool) l l' :
  Permutation l l' ->
  (forall i i' x, nth_error l i = Some x -> nth_error l' i' = Some x -> P i x = P' i' x) ->
  forallb (fun e => let '(i, x) := e in P i x) (indexed l) = forallb (fun e => let '(i, x) := e in P' i x) (indexed l').
Proof.
  intros Pm H. destruct (forallb (fun e => let '(i, x) := e in P i x) (indexed l)) eqn:E; symmetry.
  - apply forallb_indexed_iff. intros i' x E'. simpl.
    assert (Hx : In x l) by (apply Permutation_in with l'; [apply Permutation_sym; assumption | eapply nth_error_In; eassumption]).
    apply In_nth_error in Hx as [i Ei]. rewrite <- (H i i' x Ei E'). apply (proj1 (forallb_indexed_iff _ l) E i x Ei).
  - apply not_true_iff_false. intro E'. apply not_true_iff_false in E. apply E.
    apply forallb_indexed_iff. intros i x Ei. simpl.
    assert (Hx : In x l') by (apply Permutation_in with l; [assumption | eapply nth_error_In; eassumption]).
    apply In_nth_error in Hx as [i' Ei']. rewrite (H i i' x Ei Ei'). apply (proj1 (forallb_indexed_iff _ l') E' i' x Ei').
Qed.

Lemma can_step_alike m m' i i' t :
  machines_alike m m' -> ready m -> nth_error (tasks m) i = Some t -> nth_error (tasks m') i' = Some t ->
  can_step improve final cells_of shape_of rule declare m i t = can_step improve final cells_of shape_of rule declare m' i' t.
Proof.
  intros H R Hi Hi'. pose proof (step_task_alike m m' i i' t H R Hi Hi') as S. unfold can_step.
  destruct (step_task _ _ _ _ _ m i t), (step_task _ _ _ _ _ m' i' t); simpl in S; tauto.
Qed.

Lemma has_left_alike m m' f : machines_alike m m' -> has_left m f = has_left m' f.
Proof. intro H. unfold has_left. destruct (fact_of_code f); [apply gone_alike; assumption | reflexivity]. Qed.

Lemma stable_in_alike m m' g home :
  machines_alike m m' -> ready m ->
  stable_in improve final cells_of shape_of rule declare m g home = stable_in improve final cells_of shape_of rule declare m' g home.
Proof.
  intros H R. unfold stable_in.
  apply (forallb_indexed_alike
           (fun i t => negb (within m (group_of t) g) || (negb (can_step improve final cells_of shape_of rule declare m i t) &&
              (opener t || answering t || untold (waits_on t) || made_inside m home (waits_on t) || has_left m (waits_on t))))
           (fun i t => negb (within m' (group_of t) g) || (negb (can_step improve final cells_of shape_of rule declare m' i t) &&
              (opener t || answering t || untold (waits_on t) || made_inside m' home (waits_on t) || has_left m' (waits_on t))))).
  - apply up_to_eq, H.
  - intros i i' t Ei Ei'. rewrite (within_alike m m' _ g H), (can_step_alike m m' i i' t H R Ei Ei'),
      (made_inside_alike m m' home _ H), (has_left_alike m m' _ H). reflexivity.
Qed.

Lemma stable_alike m m' g : machines_alike m m' -> ready m ->
  stable improve final cells_of shape_of rule declare m g = stable improve final cells_of shape_of rule declare m' g.
Proof. intros H R. unfold stable. rewrite (frame_of_alike m m' g H). apply stable_in_alike; assumption. Qed.

Lemma stable_alone_alike m m' g : machines_alike m m' -> ready m ->
  stable_alone improve final cells_of shape_of rule declare m g = stable_alone improve final cells_of shape_of rule declare m' g.
Proof. intros H R. apply stable_in_alike; assumption. Qed.

Lemma forallb_perm {A} (p : A -> bool) l l' : Permutation l l' -> forallb p l = forallb p l'.
Proof. induction 1; simpl; try reflexivity; [congruence | | congruence]. destruct (p x), (p y); reflexivity. Qed.

Lemma forallb_groups_alike m m' (p p' : group -> bool) :
  machines_alike m m' -> (forall h h', group_alike h h' -> p h = p' h') -> forallb p (groups m) = forallb p' (groups m').
Proof.
  intros [(_ & [l1 [P F]] & _) _] Hp. rewrite (forallb_perm p _ _ P).
  clear P. induction F as [| x y l l' Hxy F IH]; simpl; [reflexivity |]. rewrite (Hp x y Hxy), IH. reflexivity.
Qed.

Lemma inner_stable_alike m m' a : machines_alike m m' -> ready m ->
  forallb (fun x => negb (strictly m (gid x) a) || negb (stable improve final cells_of shape_of rule declare m (gid x))) (groups m) =
  forallb (fun x => negb (strictly m' (gid x) a) || negb (stable improve final cells_of shape_of rule declare m' (gid x))) (groups m').
Proof.
  intros H R. apply forallb_groups_alike; [assumption |].
  intros x x' (Hx & _). rewrite Hx, (strictly_alike m m' _ _ H), (stable_alike m m' _ H R). reflexivity.
Qed.

Lemma deferring_alike m m' h h' :
  machines_alike m m' -> ready m -> group_alike h h' ->
  deferring improve final cells_of shape_of rule declare m h = deferring improve final cells_of shape_of rule declare m' h'.
Proof.
  intros H R (Hg & Hu & Hk & Hm & [He Hfz] & Hl & Hc). unfold deferring, throws. rewrite Hk, Hm, Hg.
  destruct (kind h'); try reflexivity. destruct (main h') as [[v | d] |]; try reflexivity.
  all: rewrite (stable_alone_alike m m' _ H R), (inner_stable_alike m m' _ H R); reflexivity.
Qed.

Lemma settled_alike m m' g : machines_alike m m' -> ready m ->
  settled improve final cells_of shape_of rule declare m g = settled improve final cells_of shape_of rule declare m' g.
Proof.
  intros H R. unfold settled. rewrite (stable_alike m m' g H R). f_equal.
  apply forallb_groups_alike; [assumption |]. intros h h' Hh. pose proof Hh as (Hg & _).
  rewrite Hg, (strictly_alike m m' _ g H), (stable_alike m m' _ H R), (deferring_alike m m' h h' H R Hh). reflexivity.
Qed.

(* ------------------------------------------------------------ choosing *)

Section LeastAt.
Variable T K : Type.
Variable key : T -> K.
Variable ltk : K -> K -> bool.
Hypothesis S : strict K ltk.
Hypothesis key_dec : forall a b : K, {a = b} + {a <> b}.

Lemma filter_indexed_nil (ok : T -> bool) l :
  filter (fun e => ok (snd e)) (indexed l) = [] -> forall x, In x l -> ok x = false.
Proof.
  intros E x Hx. apply In_nth_error in Hx as [i Ei]. destruct (ok x) eqn:Ox; [| reflexivity].
  assert (In (i, x) (filter (fun e => ok (snd e)) (indexed l))) by (apply filter_In; split; [apply nth_in_indexed; assumption | assumption]).
  rewrite E in H. contradiction.
Qed.

Lemma least_at_alike (ok : T -> bool) l l' :
  Permutation l l' -> NoDup (map key (filter ok l)) ->
  match least_at ok (fun a b => ltk (key a) (key b)) l, least_at ok (fun a b => ltk (key a) (key b)) l' with
  | Some i, Some i' => exists x, nth_error l i = Some x /\ nth_error l' i' = Some x
  | None, None => True | _, _ => False end.
Proof.
  intros P N. pose proof S as [Asym Tot Tr]. unfold least_at, least.
  set (key2 := fun e : nat * T => key (snd e)).
  change (fun acc x => match acc with Some y => if ltk (key (snd x)) (key (snd y)) then Some x else acc | None => Some x end)
    with (least_step (nat * T) K key2 ltk).
  destruct (fold_left (least_step _ _ key2 ltk) (filter (fun e => ok (snd e)) (indexed l)) None) as [[i x] |] eqn:E,
           (fold_left (least_step _ _ key2 ltk) (filter (fun e => ok (snd e)) (indexed l')) None) as [[i' x'] |] eqn:E'; simpl.
  - destruct (least_low _ _ key2 ltk S (fun a b => key_dec a b) _ None _ E) as [Low [D | Mx]]; [discriminate |].
    destruct (least_low _ _ key2 ltk S (fun a b => key_dec a b) _ None _ E') as [Low' [D' | Mx']]; [discriminate |].
    apply filter_In in Mx as [Mx Ox], Mx' as [Mx' Ox']. simpl in Ox, Ox'.
    apply in_indexed in Mx, Mx'.
    assert (Hx' : In x' l) by (apply Permutation_in with l'; [apply Permutation_sym; assumption | eapply nth_error_In; eassumption]).
    assert (Hx : In x l') by (apply Permutation_in with l; [assumption | eapply nth_error_In; eassumption]).
    assert (Ek : key x = key x').
    { destruct (key_dec (key x) (key x')) as [Ek | Nk]; [assumption | exfalso].
      apply In_nth_error in Hx' as [j Ej]. apply In_nth_error in Hx as [j' Ej'].
      pose proof (Low (j, x') (or_intror (proj2 (filter_In _ _ _) (conj (nth_in_indexed _ _ _ Ej) Ox'))) (fun e => Nk (eq_sym e))) as L1.
      pose proof (Low' (j', x) (or_intror (proj2 (filter_In _ _ _) (conj (nth_in_indexed _ _ _ Ej') Ox))) Nk) as L2.
      unfold key2 in L1, L2; simpl in L1, L2. rewrite (Asym _ _ L1) in L2. discriminate. }
    assert (x = x').
    { apply (key_inj _ _ key (filter ok l)); [assumption | apply filter_In; split; [eapply nth_error_In; eassumption | assumption]
                                                       | apply filter_In; split; assumption | assumption]. }
    subst x'. exists x. split; assumption.
  - apply least_none in E' as [_ E']. destruct (least_low _ _ key2 ltk S (fun a b => key_dec a b) _ None _ E) as [_ [D | Mx]]; [discriminate |].
    apply filter_In in Mx as [Mx Ox]. simpl in Ox. apply in_indexed in Mx.
    assert (Hx : In x l') by (apply Permutation_in with l; [assumption | eapply nth_error_In; eassumption]).
    rewrite (filter_indexed_nil ok l' E' x Hx) in Ox. discriminate.
  - apply least_none in E as [_ E]. destruct (least_low _ _ key2 ltk S (fun a b => key_dec a b) _ None _ E') as [_ [D | Mx]]; [discriminate |].
    apply filter_In in Mx as [Mx Ox]. simpl in Ox. apply in_indexed in Mx.
    assert (Hx : In x' l) by (apply Permutation_in with l'; [apply Permutation_sym; assumption | eapply nth_error_In; eassumption]).
    rewrite (filter_indexed_nil ok l E x' Hx) in Ox. discriminate.
  - exact Logic.I.
Qed.
End LeastAt.

Definition item_key (e : item) := (snd (fst e), place_of (snd e)).
Definition item_lt (a b : nat * list nat) := Nat.ltb (fst a) (fst b) || (Nat.eqb (fst a) (fst b) && earlier (snd a) (snd b)).

Lemma item_lt_strict : strict (nat * list nat) item_lt.
Proof.
  pose proof earlier_strict as [EA ET ETr]. unfold item_lt. constructor.
  - intros [s p] [s' p'] H; simpl in *. apply orb_true_iff in H as [H | H].
    + apply Nat.ltb_lt in H. apply orb_false_iff. split; [apply Nat.ltb_ge; lia | apply andb_false_iff; left; apply Nat.eqb_neq; lia].
    + apply andb_prop in H as [E H]. apply Nat.eqb_eq in E. subst. rewrite Nat.ltb_irrefl, Nat.eqb_refl. simpl. apply EA. assumption.
  - intros [s p] [s' p'] H; simpl. destruct (Nat.lt_trichotomy s s') as [Hl | [-> | Hl]].
    + left. apply orb_true_iff. left. apply Nat.ltb_lt. assumption.
    + rewrite Nat.ltb_irrefl, Nat.eqb_refl. simpl. apply ET. intro E. apply H. congruence.
    + right. apply orb_true_iff. left. apply Nat.ltb_lt. assumption.
  - intros [s p] [s' p'] [s'' p''] H1 H2; simpl in *. apply orb_true_iff in H1, H2. apply orb_true_iff.
    destruct H1 as [H1 | H1], H2 as [H2 | H2].
    + left. apply Nat.ltb_lt in H1, H2. apply Nat.ltb_lt. lia.
    + left. apply Nat.ltb_lt in H1. apply andb_prop in H2 as [E _]. apply Nat.eqb_eq in E. apply Nat.ltb_lt. lia.
    + left. apply Nat.ltb_lt in H2. apply andb_prop in H1 as [E _]. apply Nat.eqb_eq in E. apply Nat.ltb_lt. lia.
    + right. apply andb_prop in H1 as [E1 H1], H2 as [E2 H2]. apply Nat.eqb_eq in E1, E2. subst.
      rewrite Nat.eqb_refl. simpl. eapply ETr; eassumption.
Qed.

Lemma before_item_key a b : before_item a b = item_lt (item_key a) (item_key b).
Proof. destruct a as [[x s] t], b as [[x' s'] t']. reflexivity. Qed.

Lemma least_at_ext {A} (ok : A -> bool) (lt lt' : A -> A -> bool) l :
  (forall a b, lt a b = lt' a b) -> least_at ok lt l = least_at ok lt' l.
Proof.
  intro H. unfold least_at, least. f_equal. generalize (@None (nat * A)).
  induction (filter (fun e => ok (snd e)) (indexed l)) as [| x xs IH]; intro acc; simpl; [reflexivity |].
  rewrite <- IH. f_equal. destruct acc; [rewrite H |]; reflexivity.
Qed.

Lemma pair_dec : forall a b : nat * list nat, {a = b} + {a <> b}.
Proof. decide equality; [apply list_eq_dec, Nat.eq_dec | apply Nat.eq_dec]. Qed.

Lemma nodup_filter_map {A B} (f : A -> B) (p : A -> bool) l : NoDup (map f l) -> NoDup (map f (filter p l)).
Proof.
  induction l as [| x l IH]; intro N; simpl; [constructor |]. inversion N as [| ? ? Hx N1]; subst.
  destruct (p x); simpl; [constructor; [| apply IH; assumption] | apply IH; assumption].
  intro Hin. apply Hx. apply in_map_iff in Hin as [y [Ey Hy]]. apply filter_In in Hy as [Hy _]. rewrite <- Ey. apply in_map. assumption.
Qed.

Lemma attempted_trial_alike m m' i i' t body k :
  machines_alike m m' -> nth_error (tasks m) i = Some t -> nth_error (tasks m') i' = Some t ->
  alike (attempted m i t body k Trial) (attempted m' i' t body k Trial).
Proof.
  intros H Hi Hi'. pose proof (machines_alike_replace m m' i i' t [] H Hi Hi') as H1.
  pose proof H1 as [(A & G & W & I & X & V) _].
  unfold attempted. cbv zeta.
  set (m1 := replace m i []) in *. set (m1' := replace m' i' []) in *. set (g := group_of t). set (n := advance (place_of t)).
  pose proof (rehomed_alike m1 m1' g n H1) as (A3 & G3 & W3 & I3 & X3 & V3).
  assert (Hs : saved_alike
     (Saved (filter (fun u => within m1 (group_of u) g) (tasks m1)) (filter (fun h => strictly m1 (gid h) g) (groups m1))
            (filter (fun e => strictly m1 (fst (fst e)) g) (awaiting m1)) (filter (fun e => within m1 (fst (fst e)) g) (items m1))
            (filter (fun e => strictly m1 (trial_of e) g) (aside m1)))
     (Saved (filter (fun u => within m1' (group_of u) g) (tasks m1')) (filter (fun h => strictly m1' (gid h) g) (groups m1'))
            (filter (fun e => strictly m1' (fst (fst e)) g) (awaiting m1')) (filter (fun e => within m1' (fst (fst e)) g) (items m1'))
            (filter (fun e => strictly m1' (trial_of e) g) (aside m1')))).
  { constructor; apply up_to_filter; try assumption.
    - intros x y ->. apply within_alike. assumption.
    - intros x y (Hg & _). rewrite Hg. apply strictly_alike. assumption.
    - intros x y ->. apply strictly_alike. assumption.
    - intros x y ->. apply within_alike. assumption.
    - intros x y Hxy. inversion Hxy; subst. apply strictly_alike. assumption. }
  split; [| split; [| split; [| split; [| split]]]]; simpl; try (apply up_to_cons; [reflexivity |]); try assumption.
  - apply up_to_cons; [apply group_alike_refl | assumption].
  - apply up_to_cons; [constructor; assumption | assumption].
Qed.

Lemma again_alike m m' g q key y start :
  machines_alike m m' -> alike (again m g q key y start) (again m' g q key y start).
Proof.
  intro H. pose proof (cleared_alike m m' g H) as (A & G & W & I & X & V). unfold again. rewrite (up_of_alike m m' g H).
  split; [| split; [| split; [| split; [| split]]]]; simpl; try assumption.
  - apply up_to_cons; [reflexivity | assumption].
  - apply up_to_cons; [apply group_alike_refl | assumption].
Qed.

Lemma up_to_gids (la la' : list group) : up_to group_alike la la' -> Permutation (map gid la) (map gid la').
Proof.
  intros [l1 [P F]]. eapply Permutation_trans; [apply Permutation_map, P |].
  replace (map gid la') with (map gid l1); [apply Permutation_refl |]. clear P.
  induction F as [| x y l2 l2' (Hg & _) F IH]; simpl; congruence.
Qed.

Lemma existsb_map_gid (P : list nat -> bool) (la : list group) : existsb (fun x => P (gid x)) la = existsb P (map gid la).
Proof. induction la; simpl; congruence. Qed.

Lemma stuck_inside_alike m m' g :
  machines_alike m m' -> Permutation (stuck_inside m g) (stuck_inside m' g) /\ NoDup (stuck_inside m g).
Proof.
  intro H. pose proof H as [(_ & G & _) [N N']]. unfold stuck_inside. rewrite (through_alike m m' g H).
  destruct (through m' g); [split; [apply Permutation_refl | repeat constructor; auto] |].
  assert (Hi : up_to group_alike (filter (fun h => strictly m (gid h) g) (groups m)) (filter (fun h => strictly m' (gid h) g) (groups m'))).
  { apply up_to_filter; [| assumption]. intros x y (Hg & _). rewrite Hg. apply strictly_alike. assumption. }
  pose proof (up_to_gids _ _ Hi) as Pg.
  assert (Ni : NoDup (map gid (filter (fun h => strictly m (gid h) g) (groups m)))) by (apply nodup_filter_map; assumption).
  set (inner := filter (fun h => strictly m (gid h) g) (groups m)) in *.
  set (inner' := filter (fun h => strictly m' (gid h) g) (groups m')) in *.
  cbv zeta.
  assert (E : forall P, existsb P (map gid inner) = existsb P (map gid inner')) by (intro; apply existsb_perm; assumption).
  split.
  - match goal with |- Permutation (match ?a with _ => _ end) (match ?b with _ => _ end) =>
      assert (Pab : Permutation a b); [| destruct a, b; try apply Permutation_refl; try assumption;
                                         try (apply Permutation_nil in Pab; discriminate);
                                         try (apply Permutation_sym, Permutation_nil in Pab; discriminate)] end.
    eapply Permutation_trans; [apply Permutation_filter, Pg |]. erewrite filter_ext; [apply Permutation_refl |].
    intro h. rewrite (existsb_map_gid (fun x => strictly m x h)), (existsb_map_gid (fun x => strictly m' x h)),
      (existsb_map_gid (fun x => through m x && strictly m h x)), (existsb_map_gid (fun x => through m' x && strictly m' h x)).
    rewrite (through_alike m m' h H), !E.
    f_equal; [f_equal; f_equal; apply existsb_ext_in; intros x _; apply strictly_alike; assumption |].
    f_equal. apply existsb_ext_in. intros x _. rewrite (through_alike m m' x H), (strictly_alike m m' h x H). reflexivity.
  - match goal with |- NoDup (match ?a with _ => _ end) => assert (Na : NoDup a) by (apply NoDup_filter; assumption);
      destruct a; [repeat constructor; auto | assumption] end.
Qed.

Lemma least_at_ok_ext {A} (ok ok' : A -> bool) (lt : A -> A -> bool) l :
  (forall x, ok x = ok' x) -> least_at ok lt l = least_at ok' lt l.
Proof. intro H. unfold least_at. f_equal. f_equal. apply filter_ext. intro e. apply H. Qed.

Lemma machines_alike_said m m' sa sa' : machines_alike m m' -> machines_alike (with_said m sa) (with_said m' sa').
Proof. intros [H N]. split; [apply alike_said; assumption | exact N]. Qed.

(* Openers are chosen by place, then group: a strict total order on the
   pairs, which openers_apart keeps distinct. *)
Definition opener_key (t : task) := (place_of t, group_of t).
Definition opener_lt (a b : list nat * list nat) := earlier (fst a) (fst b) || (same_path (fst a) (fst b) && earlier (snd a) (snd b)).

Lemma opener_lt_strict : strict (list nat * list nat) opener_lt.
Proof.
  pose proof earlier_strict as [EA ET ETr]. unfold opener_lt. constructor.
  - intros [p g] [p' g'] H; simpl in *. apply orb_true_iff in H as [H | H].
    + rewrite (EA _ _ H). simpl. destruct (same_path p' p) eqn:E; [| reflexivity].
      apply same_path_true in E. subst p'. exfalso. pose proof (EA _ _ H). congruence.
    + apply andb_prop in H as [E H]. apply same_path_true in E. subst p'.
      assert (Ep : earlier p p = false) by (destruct (earlier p p) eqn:Q; [pose proof (EA _ _ Q); congruence | reflexivity]).
      rewrite Ep, same_path_refl. simpl. apply EA. assumption.
  - intros [p g] [p' g'] H; simpl. destruct (list_eq_dec Nat.eq_dec p p') as [-> | Np].
    + rewrite same_path_refl. simpl.
      assert (Ep : earlier p' p' = false) by (destruct (earlier p' p') eqn:Q; [pose proof (EA _ _ Q); congruence | reflexivity]).
      rewrite Ep. simpl. apply ET. intro E. apply H. congruence.
    + destruct (ET p p' Np) as [L | L]; [left | right]; rewrite L; reflexivity.
  - intros [p g] [p' g'] [p'' g''] H1 H2; simpl in *. apply orb_true_iff in H1, H2. apply orb_true_iff.
    destruct H1 as [H1 | H1], H2 as [H2 | H2].
    + left. eapply ETr; eassumption.
    + left. apply andb_prop in H2 as [E _]. apply same_path_true in E. subst. assumption.
    + left. apply andb_prop in H1 as [E _]. apply same_path_true in E. subst. assumption.
    + right. apply andb_prop in H1 as [E1 H1], H2 as [E2 H2]. apply same_path_true in E1, E2. subst.
      rewrite same_path_refl. simpl. eapply ETr; eassumption.
Qed.

Lemma pair_lists_dec : forall a b : list nat * list nat, {a = b} + {a <> b}.
Proof. decide equality; apply list_eq_dec, Nat.eq_dec. Qed.

Lemma openers_keys (p : task -> bool) l :
  (forall t, p t = true -> opener t = true) ->
  NoDup (map (fun t => (group_of t, place_of t)) (filter opener l)) -> NoDup (map opener_key (filter p l)).
Proof.
  intro Hp. induction l as [| x l IH]; intro N; simpl in *; [constructor |].
  destruct (p x) eqn:Px.
  - rewrite (Hp x Px) in N. simpl in N. inversion N as [| ? ? Hx N1]; subst. simpl. constructor; [| apply IH; assumption].
    intro Hin. apply in_map_iff in Hin as [y [Ey Hy]]. apply filter_In in Hy as [Hy Py]. apply Hx.
    apply in_map_iff. exists y. split; [unfold opener_key in Ey; injection Ey as -> ->; reflexivity |].
    apply filter_In. split; [assumption | apply Hp; assumption].
  - apply IH. destruct (opener x); simpl in N; [inversion N; assumption | assumption].
Qed.

(* ------------------------------------------------------------ freezing *)

Lemma list_max_perm l l' : Permutation l l' -> list_max l = list_max l'.
Proof. unfold list_max. induction 1; simpl; lia. Qed.

Lemma flat_map_perm {A B} (f : A -> list B) l l' : Permutation l l' -> Permutation (flat_map f l) (flat_map f l').
Proof.
  induction 1; simpl; auto.
  - apply Permutation_app_head. assumption.
  - rewrite !app_assoc. apply Permutation_app_tail, Permutation_app_comm.
  - eapply perm_trans; eassumption.
Qed.

Lemma held_whole_alike m m' g f : machines_alike m m' -> held_whole improve whole m g f = held_whole improve whole m' g f.
Proof. intro H. unfold held_whole. rewrite (held_alike m m' g f H). reflexivity. Qed.

Lemma reads_whole_alike m m' g t : machines_alike m m' -> reads_whole whole m g t = reads_whole whole m' g t.
Proof.
  intro H. unfold reads_whole. destruct (prog_of t) as [| [] | | | |]; try reflexivity.
  rewrite (within_alike m m' _ _ H), (made_here_alike m m' _ _ H). reflexivity.
Qed.

Lemma to_freeze_alike m m' g : machines_alike m m' -> to_freeze whole m g = to_freeze whole m' g.
Proof.
  intro H. unfold to_freeze.
  rewrite (flat_map_ext _ (fun t => match reads_whole whole m' g t with Some c => [c] | None => [] end))
    by (intro; rewrite (reads_whole_alike m m' g _ H); reflexivity).
  pose proof (flat_map_perm (fun t => match reads_whole whole m' g t with Some c => [c] | None => [] end) _ _
                (up_to_eq _ _ (proj1 (proj1 H)))) as P.
  destruct (flat_map _ (tasks m)) as [| c l] eqn:E1, (flat_map _ (tasks m')) as [| c' l'] eqn:E2.
  - reflexivity.
  - apply Permutation_nil in P. discriminate.
  - apply Permutation_sym, Permutation_nil in P. discriminate.
  - f_equal. apply list_max_perm. assumption.
Qed.

Lemma answered_alike m m' g c v t : machines_alike m m' -> answered m g c v t = answered m' g c v t.
Proof. intro H. unfold answered. destruct (prog_of t) as [| [] | | | |]; try reflexivity. rewrite (within_alike m m' _ _ H). reflexivity. Qed.

Lemma freeze_alike m m' g c : machines_alike m m' -> alike (freeze improve whole m g c) (freeze improve whole m' g c).
Proof.
  intro H. unfold freeze. pose proof (find_group_alike m m' g H) as F. rewrite (held_whole_alike m m' g c H).
  destruct (find_group m g) as [h |], (find_group m' g) as [h' |]; simpl in F; try contradiction.
  - destruct (held_whole improve whole m' g c) as [v |]; [| exact (proj1 H)].
    destruct F as (Hg & Hu & Hk & Hm & [He Hfz] & Hl & Hc).
    assert (S : machines_alike (set_group m (Group (gid h) (up h) (kind h) (layer h) (made h) (main h) (ends h) ((c, v) :: frozen h)))
                               (set_group m' (Group (gid h') (up h') (kind h') (layer h') (made h') (main h') (ends h') ((c, v) :: frozen h')))).
    { apply machines_alike_set_group; [assumption |]. unfold group_alike; simpl. rewrite Hfz.
      repeat split; try assumption; apply Hc. }
    apply alike_tasks; [exact (proj1 S) |]. simpl.
    rewrite (map_ext _ (answered m' g c v)) by (intro; apply answered_alike; assumption).
    apply Permutation_map, up_to_eq, (proj1 H).
  - destruct (held_whole improve whole m' g c); exact (proj1 H).
Qed.

Theorem group_step_alike m m' g :
  machines_alike m m' -> ready m -> openers_apart m -> items_apart m ->
  ostep_alike (group_step improve final whole cells_of shape_of rule declare m g) (group_step improve final whole cells_of shape_of rule declare m' g).
Proof.
  intros H R Op It. pose proof H as [(A & G & W & I & X & V) [N N']].
  unfold group_step. rewrite (settled_alike m m' g H R). destruct (negb (settled _ _ _ _ _ m' g)); [exact Logic.I |].
  pose proof (find_group_alike m m' g H) as F.
  destruct (find_group m g) as [h |], (find_group m' g) as [h' |]; simpl in F; try contradiction; [| exact Logic.I].
  rewrite (deferring_alike m m' h h' H R F). destruct (deferring _ _ _ _ _ m' h'); [exact Logic.I |].
  cbv zeta.
  rewrite (least_at_ok_ext (fun t => same_path (attempt_of m (group_of t)) g && opener t)
                           (fun t => same_path (attempt_of m' (group_of t)) g && opener t))
    by (intro; rewrite (attempt_of_alike m m' _ H); reflexivity).
  rewrite !(least_at_ext _ before_opener (fun a b => opener_lt (opener_key a) (opener_key b))) by reflexivity.
  pose proof (least_at_alike task (list nat * list nat) opener_key opener_lt opener_lt_strict pair_lists_dec
                (fun t => same_path (attempt_of m' (group_of t)) g && opener t) (tasks m) (tasks m') (up_to_eq _ _ A)
                (openers_keys _ (tasks m) (fun t E => proj2 (andb_prop _ _ E)) Op)) as LA.
  destruct (least_at _ _ (tasks m)) as [i |], (least_at _ _ (tasks m')) as [i' |]; try contradiction.
  - destruct LA as [x [Ex Ex']]. rewrite Ex, Ex'. destruct (prog_of x); try exact Logic.I.
    apply attempted_trial_alike; assumption.
  - (* what a settled group with no trial to open does *)
    assert (Href : ostep_alike
      (match least (fun a b => earlier a b) (stuck_inside m g) with
       | Some c => Some (drop (with_said m (waited m c ++ said m)) c None) | None => None end)
      (match least (fun a b => earlier a b) (stuck_inside m' g) with
       | Some c => Some (drop (with_said m' (waited m' c ++ said m')) c None) | None => None end)).
    { destruct (stuck_inside_alike m m' g H) as [Ps Ns].
      unfold least. change (fun acc x => match acc with Some y => if earlier x y then Some x else acc | None => Some x end)
        with (least_step (list nat) (list nat) (fun x => x) earlier).
      rewrite (least_perm _ _ (fun x => x) earlier earlier_strict (list_eq_dec Nat.eq_dec) _ _ Ps) by (rewrite map_id; assumption).
      destruct (fold_left _ (stuck_inside m' g) None); [| exact Logic.I].
      apply drop_alike; [apply machines_alike_said; assumption | apply (ready_same m); [reflexivity | reflexivity | assumption] | tauto]. }
    assert (Hch : ostep_alike
      (match least_at (fun e => same_path (attempt_of m (fst (fst e))) g) before_item (items m) with
       | Some j => match nth_error (items m) j with
                   | Some (_, _, t) => Some (with_items (with_tasks m (t :: tasks m)) (without j (items m))) | None => None end
       | None => None end)
      (match least_at (fun e => same_path (attempt_of m' (fst (fst e))) g) before_item (items m') with
       | Some j => match nth_error (items m') j with
                   | Some (_, _, t) => Some (with_items (with_tasks m' (t :: tasks m')) (without j (items m'))) | None => None end
       | None => None end)).
    { rewrite (least_at_ok_ext (fun e => same_path (attempt_of m (fst (fst e))) g) (fun e => same_path (attempt_of m' (fst (fst e))) g))
        by (intro; rewrite (attempt_of_alike m m' _ H); reflexivity).
      rewrite !(least_at_ext _ before_item (fun a b => item_lt (item_key a) (item_key b))) by apply before_item_key.
      pose proof (least_at_alike item (nat * list nat) item_key item_lt item_lt_strict pair_dec
                    (fun e => same_path (attempt_of m' (fst (fst e))) g) (items m) (items m') (up_to_eq _ _ I)
                    (nodup_filter_map _ _ _ It)) as LB.
      destruct (least_at _ _ (items m)) as [j |], (least_at _ _ (items m')) as [j' |]; try contradiction; [| exact Logic.I].
      destruct LB as [[[a s] t] [Ej Ej']]. rewrite Ej, Ej'.
      apply alike_items; [apply alike_tasks; [exact (proj1 H) | apply perm_skip, up_to_eq, A] |].
      apply perm_up_to. eapply without_alike; [apply up_to_eq, I | eassumption | eassumption]. }
    destruct F as (Hg & Hu & Hk & Hm & [He Hfz] & Hl & Hc). rewrite Hm, Hk.
    assert (Hblk : existsb (fun t => within m (group_of t) g) (tasks m) = existsb (fun t => within m' (group_of t) g) (tasks m')).
    { rewrite (existsb_ext_in _ (fun t => within m' (group_of t) g)) by (intros; apply within_alike; assumption).
      apply existsb_perm, up_to_eq, A. }
    assert (Hopen : existsb (fun x => strictly m (gid x) g) (groups m) = existsb (fun x => strictly m' (gid x) g) (groups m')).
    { apply existsb_groups_alike; [assumption |]. intros x y (Hx & _). rewrite Hx. apply strictly_alike. assumption. }
    rewrite Hblk, Hopen.
    (* a fact read whole frozen, where no item is left *)
    assert (Hmine : existsb (fun e => same_path (attempt_of m (fst (fst e))) g) (items m)
                    = existsb (fun e => same_path (attempt_of m' (fst (fst e))) g) (items m')).
    { rewrite (existsb_ext_in _ (fun e => same_path (attempt_of m' (fst (fst e))) g))
        by (intros; rewrite (attempt_of_alike m m' _ H); reflexivity).
      apply existsb_perm, up_to_eq, I. }
    rewrite Hmine, (to_freeze_alike m m' g H).
    assert (Hfr : forall c, alike (freeze improve whole m g c) (freeze improve whole m' g c)) by (intro; apply freeze_alike; assumption).
    destruct (existsb (fun e => same_path (attempt_of m' (fst (fst e))) g) (items m'));
      [| destruct (to_freeze whole m' g) as [c |]].
    all: destruct (main h') as [[v | d] |], (kind h'); simpl;
      try exact (Hfr _);
      try exact Href;
      try (apply ended_alike; try assumption; try apply nodup_filter_one; try apply R; tauto);
      try (apply keep_alike; assumption);
      try (destruct (join_of (declare q) x v); simpl;
           [apply again_alike; assumption | apply ended_alike; try assumption; try apply nodup_filter_one; try apply R; tauto]).
    all: try (revert Hch;
      destruct (least_at (fun e => same_path (attempt_of m (fst (fst e))) g) before_item (items m)) as [j |];
      destruct (least_at (fun e => same_path (attempt_of m' (fst (fst e))) g) before_item (items m')) as [j' |]; simpl;
      try (destruct (nth_error (items m) j) as [[[? ?] ?] |]); try (destruct (nth_error (items m') j') as [[[? ?] ?] |]);
      simpl; intro Hch; try contradiction; try exact Hch; try exact Href; try exact Logic.I;
      try (match goal with |- context [if ?b then _ else _] => destruct b; [apply keep_alike; assumption | first [exact Href | exact (Hfr _)]] end);
      try exact (Hfr _)).
Qed.

(* ------------------------------------------------------------ a frozen fact moved *)

(* Every group still sees each fact it froze at the value it froze. *)
Definition frozen_hold (m : machine) :=
  forall h e, In h (groups m) -> In e (frozen h) -> held_whole improve whole m (gid h) (fst e) = Some (snd e).

Lemma moved_frozen_none m : moved_frozen improve whole m = None <-> frozen_hold m.
Proof.
  unfold moved_frozen, frozen_hold.
  destruct (List.find _ (flat_map _ (groups m))) as [[y [f v]] |] eqn:E.
  - split; [discriminate |]. intro Hd. exfalso. apply find_some in E as [Hin P].
    apply in_flat_map in Hin as [h [Hh Hin]]. apply in_map_iff in Hin as [e [Ee He]]. injection Ee as Ey Ee. subst y e.
    pose proof (Hd h (f, v) Hh He) as Q. simpl in Q. rewrite Q, Nat.eqb_refl in P. discriminate.
  - split; [| reflexivity]. intros _ h [f v] Hh He. simpl.
    assert (Hin : In (gid h, (f, v)) (flat_map (fun h => map (fun e => (gid h, e)) (frozen h)) (groups m)))
      by (apply in_flat_map; exists h; split; [assumption | apply in_map_iff; exists (f, v); split; [reflexivity | assumption]]).
    pose proof (find_none _ _ E _ Hin) as P. simpl in P.
    destruct (held_whole improve whole m (gid h) f) as [w |]; [| discriminate].
    destruct (Nat.eqb w v) eqn:Q; [apply Nat.eqb_eq in Q; subst; reflexivity | discriminate].
Qed.

Lemma nodup_gid_inj (l : list group) x y : NoDup (map gid l) -> In x l -> In y l -> gid x = gid y -> x = y.
Proof.
  induction l as [| z l IH]; simpl; intros N Hx Hy E; [contradiction |].
  inversion N as [| ? ? Nz Nl]; subst.
  destruct Hx as [<- | Hx], Hy as [<- | Hy]; auto.
  - exfalso. apply Nz. rewrite E. apply in_map. assumption.
  - exfalso. apply Nz. rewrite <- E. apply in_map. assumption.
Qed.

Lemma find_gid_alike m h : names_once m -> In h (groups m) -> find_group m (gid h) = Some h.
Proof.
  intros N Hin. unfold find_group. destruct (List.find (fun x => same_path (gid x) (gid h)) (groups m)) as [x |] eqn:E.
  - apply find_some in E as [Hx Ex]. apply same_path_true in Ex. f_equal. apply (nodup_gid_inj (groups m)); assumption.
  - exfalso. apply (find_none _ _ E) in Hin. rewrite same_path_refl in Hin. discriminate.
Qed.

Lemma frozen_hold_alike m m' : machines_alike m m' -> frozen_hold m -> frozen_hold m'.
Proof.
  intros H Hd h' e Hh' He. pose proof (find_group_alike m m' (gid h') H) as F.
  rewrite (find_gid_alike m' h' (proj2 (proj2 H)) Hh') in F.
  destruct (find_group m (gid h')) as [h |] eqn:Eh; [| contradiction].
  apply find_group_some in Eh as [Hh Eg]. destruct F as (_ & _ & _ & _ & [_ Hfz] & _).
  rewrite <- (held_whole_alike m m' _ _ H), <- Eg. apply Hd; [assumption | rewrite Hfz; assumption].
Qed.

Lemma machines_alike_sym m m' : machines_alike m m' -> machines_alike m' m.
Proof. intros [A [N N']]. split; [apply (proj1 (proj2 (alike_equiv whole cells_of shape_of rule declare))); assumption | split; assumption]. Qed.

Lemma moved_frozen_alike m m' : machines_alike m m' -> (moved_frozen improve whole m = None <-> moved_frozen improve whole m' = None).
Proof.
  intro H. rewrite !moved_frozen_none. split; apply frozen_hold_alike; [assumption | apply machines_alike_sym; assumption].
Qed.

Lemma faulted_alike m m' w w' : alike m m' -> alike (faulted m w) (faulted m' w').
Proof.
  intros (_ & G & _ & _ & _ & V). unfold faulted.
  split; [| split; [| split; [| split; [| split]]]]; simpl; try assumption; try (exists []; split; constructor).
  apply up_to_filter; [| assumption]. intros x y (Hg & _). rewrite Hg. reflexivity.
Qed.

(* ------------------------------------------------------------ steps *)

Lemma in_enabled m m1 :
  In m1 (enabled improve final whole cells_of shape_of rule declare m) ->
  (exists y f x, moved_frozen improve whole m = Some (y, f, x) /\ m1 = faulted m (FedBack f y x)) \/
  (moved_frozen improve whole m = None /\
  ((exists i t, nth_error (tasks m) i = Some t /\ step_task improve final cells_of shape_of rule declare m i t = Some m1) \/
  (exists h, In h (groups m) /\ gid h <> [] /\ group_step improve final whole cells_of shape_of rule declare m (gid h) = Some m1))).
Proof.
  unfold enabled. intro H. destruct (moved_frozen improve whole m) as [[[y f] x] |] eqn:Mf.
  { left. exists y, f, x. split; [reflexivity |]. destruct H as [<- | []]. reflexivity. }
  right. split; [reflexivity |]. apply in_app_iff in H as [H | H].
  - left. apply in_flat_map in H as [[i t] [Hin H]]. simpl in H.
    destruct (step_task _ _ _ _ _ m i t) eqn:E; [| contradiction]. destruct H as [<- | []].
    exists i, t. split; [apply in_indexed; assumption | assumption].
  - right. apply in_flat_map in H as [h [Hin H]]. destruct (same_path (gid h) []) eqn:Er; [contradiction |].
    destruct (group_step _ _ _ _ _ _ m (gid h)) eqn:E; [| contradiction]. destruct H as [<- | []].
    exists h. split; [assumption | split; [intro E0; rewrite E0 in Er; discriminate | assumption]].
Qed.

Lemma enabled_task m i t m1 :
  moved_frozen improve whole m = None ->
  nth_error (tasks m) i = Some t -> step_task improve final cells_of shape_of rule declare m i t = Some m1 ->
  In m1 (enabled improve final whole cells_of shape_of rule declare m).
Proof.
  intros Mf Hi E. unfold enabled. rewrite Mf. apply in_app_iff. left. apply in_flat_map. exists (i, t).
  split; [apply nth_in_indexed; assumption | simpl; rewrite E; left; reflexivity].
Qed.

Lemma enabled_group m h m1 :
  moved_frozen improve whole m = None ->
  In h (groups m) -> gid h <> [] -> group_step improve final whole cells_of shape_of rule declare m (gid h) = Some m1 ->
  In m1 (enabled improve final whole cells_of shape_of rule declare m).
Proof.
  intros Mf Hin Hr E. unfold enabled. rewrite Mf. apply in_app_iff. right. apply in_flat_map. exists h. split; [assumption |].
  destruct (same_path (gid h) []) eqn:Er; [apply same_path_true in Er; contradiction |]. rewrite E. left. reflexivity.
Qed.

Theorem alike_step m m' m1 :
  wf improve m -> wf improve m' -> alike m m' -> In m1 (enabled improve final whole cells_of shape_of rule declare m) ->
  exists m1', In m1' (enabled improve final whole cells_of shape_of rule declare m') /\ alike m1 m1'.
Proof.
  intros (_ & Nm & _ & _ & _ & _ & Wo & _ & _ & _ & Xo & _ & Fr & Op & It & _ & _) (_ & Nm' & _) H E.
  assert (Hm : machines_alike m m') by (split; [| split]; assumption).
  assert (R : ready m) by (split; [| split]; assumption).
  destruct (in_enabled m m1 E) as [(y & f & x & Mf & ->) | [Mf [[i [t [Hi St]]] | [h [Hin [Hr Gs]]]]]].
  { destruct (moved_frozen improve whole m') as [[[y' f'] x'] |] eqn:Mf'.
    - exists (faulted m' (FedBack f' y' x')). split; [unfold enabled; rewrite Mf'; left; reflexivity |].
      apply faulted_alike. assumption.
    - apply (moved_frozen_alike m m' Hm) in Mf'. rewrite Mf' in Mf. discriminate. }
  all: assert (Mf' : moved_frozen improve whole m' = None) by (apply (moved_frozen_alike m m' Hm); assumption).
  - assert (Ht : In t (tasks m')) by (apply Permutation_in with (tasks m); [apply up_to_eq, H | eapply nth_error_In; eassumption]).
    apply In_nth_error in Ht as [i' Hi'].
    pose proof (step_task_alike m m' i i' t Hm R Hi Hi') as S. rewrite St in S.
    destruct (step_task _ _ _ _ _ m' i' t) as [m1' |] eqn:St'; [| contradiction].
    exists m1'. split; [apply (enabled_task m' i' t); assumption | assumption].
  - pose proof (group_step_alike m m' (gid h) Hm R Op It) as S. rewrite Gs in S.
    destruct (group_step _ _ _ _ _ _ m' (gid h)) as [m1' |] eqn:Gs'; [| contradiction].
    pose proof (find_group_alike m m' (gid h) Hm) as F.
    assert (Fh : find_group m (gid h) <> None).
    { unfold find_group. intro E0. pose proof (find_none _ _ E0 h Hin) as C. simpl in C. rewrite same_path_refl in C. discriminate. }
    destruct (find_group m (gid h)) as [x |], (find_group m' (gid h)) as [x' |] eqn:Ex'; simpl in F; try contradiction.
    apply find_group_some in Ex' as [Hin' Hg']. destruct F as (Hg & _).
    exists m1'. split; [| assumption]. apply (enabled_group m' x'); [assumption | assumption | congruence | rewrite Hg'; assumption].
Qed.

End Respect.
