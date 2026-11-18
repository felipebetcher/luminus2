(* What a machine's reads give is the same on two alike machines.

   Two alike machines (Independence.v) hold the same groups in another
   order, each group's layer holding the same of every fact. Where names
   are once (Invariants.v), a group is found by its name alike in both, so
   every read built on finding groups gives the same: a group's up, kind,
   end and cells, its chain, its frame and attempt, what it holds of a
   fact, what is made in or around it. Alike.v builds the steps on these. *)
From Stdlib Require Import List Arith Bool Permutation.
From Proof Require Import Design Machine Invariants Independence Alike.
Import ListNotations.

Section Respect.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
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

Lemma held_alike m m' g f : machines_alike m m' -> held improve m g f = held improve m' g f.
Proof. intro H. unfold held. rewrite (chain_alike m m' g H). apply held_in_alike. assumption. Qed.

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

Lemma seen_alike m m' t f : machines_alike m m' -> seen improve m t f = seen improve m' t f.
Proof.
  intro H. unfold seen. rewrite (held_alike m m' _ f H). destruct (fact_of_code f); [| reflexivity].
  rewrite (gone_alike m m' _ H). reflexivity.
Qed.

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
  destruct F as (Hg & Hu & Hk & Hm & He & Hl & Hc). unfold group_alike, layer_alike; simpl.
  repeat split; try assumption; [| apply Hc | apply Hc].
  intro x. simpl. destruct (Nat.eqb x f); [reflexivity | apply Hl].
Qed.

(* Told alike: the same refusal, or alike machines. *)
Definition opt_machines_alike (o o' : option machine) :=
  match o, o' with Some x, Some x' => machines_alike x x' | None, None => True | _, _ => False end.

Lemma told_in_alike m m' g f v : machines_alike m m' -> opt_machines_alike (told_in improve m g f v) (told_in improve m' g f v).
Proof.
  intro H. unfold told_in. rewrite (chain_alike m m' g H), (upto_round_alike m m' _ H), (held_in_alike m m' _ f H),
    (layer_of_alike m m' g f H).
  destruct (match held_in improve m' (upto_round m' (chain m' g)) f with
            | Some w => match improve f w v with Some _ => true | None => false end | None => true end); simpl; [| exact I].
  destruct (find (layer_of m' g) f) as [o |]; [| apply tell_in_alike; assumption].
  destruct (improve f o v) as [x |]; [| exact I]. destruct (Nat.eqb x o); [assumption | apply tell_in_alike; assumption].
Qed.

End Respect.
