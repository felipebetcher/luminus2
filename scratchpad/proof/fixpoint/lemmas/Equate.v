(* What a step keeps that only grows the groups (`grown`): every group
   as it was, but the equations added to its layer, the equations
   posted in it, and an outcome where it had none or a failure; every
   task, with the tasks it adds; and everything else. The tell's meeting
   (`equate`, `meet`, `meet_one`) is one such step, a conflict met while
   running another, a body's first answer a third. Every read `covered`
   makes of a state rises through it (`covered_grown`): a view's facts,
   holes made and chains are the same, its classes, posts and failures
   only grow, what a group failed holds is covered by its failure, and
   a decision stays where no equation added is one.

   Of the equations the meeting adds, only the first may be a decision,
   the one `equate` is asked to tell by rule: its meetings tell by none.
   A decision added at [g] where [g]'s view decides its hole none leaves
   every view's decision as it was (`decision_added`): a view that reads
   [g]'s layer before every layer that decides the hole reads, past [g],
   a prefix of [g]'s own chain, which decides none.

   Cost: none; these are proofs. *)
From Stdlib Require Import List Bool PeanoNat Arith Lia Relations.
From Proof Require Import Engine EngineStatements EngineLayer1 fixpoint.Information fixpoint.lemmas.Foundations
  fixpoint.lemmas.Classes fixpoint.lemmas.General.
From Proof Require fixpoint.lemmas.Covering.
Import ListNotations.

Section Grown.
Variable L : language.

(* [h']'s outcome is [h]'s, or [h] had none, or [h'] failed. *)
Definition outcome_grown (h h' : group) : Prop :=
  (main h' = main h /\ ends h' = ends h) \/ main h = None \/ is_failed h' = true.

(* [h'] is [h] with equations added in front, each of which [ok] takes,
   more posted, its outcome grown, and more conflicts kept. *)
Definition group_grown (ok : equality -> Prop) (h h' : group) : Prop :=
  gid h' = gid h /\ up h' = up h /\ kind_of_group h' = kind_of_group h /\ opened_at h' = opened_at h /\
  facts h' = facts h /\ (exists new, equations h' = new ++ equations h /\ forall e, In e new -> ok e) /\
  made h' = made h /\ incl (posted h) (posted h') /\ outcome_grown h h' /\
  frozen h' = frozen h /\ incl (met_here h) (met_here h') /\ kept_makers h' = kept_makers h /\
  incl (trials_given_up h) (trials_given_up h') /\ for_hole h' = for_hole h.

Definition grown (ok : equality -> Prop) (s r : state) : Prop :=
  Forall2 (group_grown ok) (groups s) (groups r) /\ incl (tasks s) (tasks r) /\
  awaiting r = awaiting s /\ choices r = choices s /\ aside r = aside s /\ verdicts r = verdicts s /\
  conflicts r = conflicts s /\ faulted r = faulted s /\ mode_of r = mode_of s.

(* What the meetings add: no decision. *)
Definition not_rule (e : equality) : Prop := by_rule e = false.

Lemma outcome_grown_trans h1 h2 h3 : outcome_grown h1 h2 -> outcome_grown h2 h3 -> outcome_grown h1 h3.
Proof.
  unfold outcome_grown, is_failed. intros [[M1 E1]|[M1|F1]] [[M2 E2]|[M2|F2]];
    try (right; left; congruence); try (right; right; assumption).
  - left; split; congruence.
  - right; right; now rewrite M2.
  - rewrite M2 in F1; discriminate F1.
Qed.

Lemma group_grown_refl ok h : group_grown ok h h.
Proof.
  repeat split; try reflexivity; try apply incl_refl; [| left; split; reflexivity].
  exists []; split; [reflexivity|intros _ []].
Qed.

Lemma group_grown_trans ok h1 h2 h3 : group_grown ok h1 h2 -> group_grown ok h2 h3 -> group_grown ok h1 h3.
Proof.
  intros (A1 & B1 & C1 & D1 & E1 & (n1 & F1 & O1) & G1 & P1 & H1 & J1 & M1 & N1 & Q1 & R1)
         (A2 & B2 & C2 & D2 & E2 & (n2 & F2 & O2) & G2 & P2 & H2 & J2 & M2 & N2 & Q2 & R2).
  repeat split; try congruence; try (eapply incl_tran; eassumption); [| eapply outcome_grown_trans; eassumption].
  exists (n2 ++ n1). split; [rewrite F2, F1, app_assoc; reflexivity|].
  intros e He; apply in_app_or in He as [He|He]; auto.
Qed.

Lemma Forall2_grown_refl ok l : Forall2 (group_grown ok) l l.
Proof. induction l; constructor; [apply group_grown_refl|assumption]. Qed.

Lemma Forall2_grown_trans ok l1 l2 l3 :
  Forall2 (group_grown ok) l1 l2 -> Forall2 (group_grown ok) l2 l3 -> Forall2 (group_grown ok) l1 l3.
Proof.
  intros H; revert l3; induction H as [|x y l1 l2 Hxy _ IH]; intros l3 H2; inversion H2; subst; constructor.
  - eapply group_grown_trans; eassumption.
  - now apply IH.
Qed.

Lemma grown_refl ok s : grown ok s s.
Proof. repeat split; try reflexivity; [apply Forall2_grown_refl|apply incl_refl]. Qed.

Lemma grown_trans ok s1 s2 s3 : grown ok s1 s2 -> grown ok s2 s3 -> grown ok s1 s3.
Proof.
  intros (G1 & T1 & A1 & C1 & X1 & V1 & K1 & F1 & M1) (G2 & T2 & A2 & C2 & X2 & V2 & K2 & F2 & M2).
  repeat split; try congruence; [eapply Forall2_grown_trans; eassumption|eapply incl_tran; eassumption].
Qed.

Lemma grown_weaker (ok ok' : equality -> Prop) s r : (forall e, ok e -> ok' e) -> grown ok s r -> grown ok' s r.
Proof.
  intros W (G & R). split; [|exact R].
  induction G as [|x y l1 l2 Hxy _ IH]; constructor; [|exact IH].
  destruct Hxy as (A & B & C & D & E & (n & F & O) & Rest). do 5 (split; [assumption|]). split; [|exact Rest].
  exists n; split; [exact F|]. intros e He; apply W, O, He.
Qed.

(* ------------------------------------------------------------ the reads of the groups *)

Section Reads.
Variables (ok : equality -> Prop) (s r : state).
Hypothesis G : Forall2 (group_grown ok) (groups s) (groups r).

Lemma gids_grown : map gid (groups r) = map gid (groups s).
Proof.
  generalize G; generalize (groups s) (groups r); intros l1 l2 H.
  induction H as [|x y l1 l2 (E & _) _ IH]; cbn; [reflexivity|]. now rewrite E, IH.
Qed.

Lemma names_apart_grown : names_apart s -> names_apart r.
Proof. unfold names_apart. now rewrite gids_grown. Qed.

Lemma find_group_grown g :
  match find_group s g, find_group r g with
  | Some h, Some h' => group_grown ok h h'
  | None, None => True
  | _, _ => False
  end.
Proof.
  unfold find_group. generalize G; generalize (groups s) (groups r); intros l1 l2 H.
  induction H as [|x y l1 l2 Hxy _ IH]; cbn; [exact I|].
  rewrite (proj1 Hxy). destruct (same_path (gid x) g); [exact Hxy|exact IH].
Qed.

Lemma up_of_grown g : up_of r g = up_of s g.
Proof.
  unfold up_of. pose proof (find_group_grown g) as F.
  destruct (find_group s g), (find_group r g); try contradiction; [apply F|reflexivity].
Qed.

Lemma kind_at_grown g : kind_at r g = kind_at s g.
Proof.
  unfold kind_at. pose proof (find_group_grown g) as F.
  destruct (find_group s g), (find_group r g); try contradiction; [apply F|reflexivity].
Qed.

Lemma climb_grown n g : climb n r g = climb n s g.
Proof. revert g; induction n as [|n IH]; intros g; cbn; [reflexivity|]. now rewrite up_of_grown, IH. Qed.

Lemma chain_grown g : chain r g = chain s g.
Proof. unfold chain. rewrite <- (Forall2_length G). apply climb_grown. Qed.

Lemma within_grown g a : within r g a = within s g a.
Proof. unfold within; now rewrite chain_grown. Qed.

Lemma layer_facts_grown g : layer_facts r g = layer_facts s g.
Proof.
  unfold layer_facts. pose proof (find_group_grown g) as F.
  destruct (find_group s g), (find_group r g); try contradiction; [apply F|reflexivity].
Qed.

Lemma made_of_grown g : made_of r g = made_of s g.
Proof.
  unfold made_of. pose proof (find_group_grown g) as F.
  destruct (find_group s g), (find_group r g); try contradiction; [apply F|reflexivity].
Qed.

Lemma layer_equations_grown g :
  exists new, layer_equations r g = new ++ layer_equations s g /\ forall e, In e new -> ok e.
Proof.
  unfold layer_equations. pose proof (find_group_grown g) as F.
  destruct (find_group s g), (find_group r g); try contradiction; [apply F|].
  exists []; split; [reflexivity|intros _ []].
Qed.

Lemma posted_of_grown g : incl (posted_of s g) (posted_of r g).
Proof.
  unfold posted_of. pose proof (find_group_grown g) as F.
  destruct (find_group s g), (find_group r g); try contradiction; [apply F|apply incl_refl].
Qed.

Lemma outcome_failed h h' : outcome_grown h h' -> is_failed h = true -> is_failed h' = true.
Proof.
  unfold outcome_grown, is_failed. intros [[M _]|[M|F]] H; [now rewrite M|rewrite M in H; discriminate H|exact F].
Qed.

Lemma failed_here_grown x :
  match find_group s x with Some h => is_failed h | None => false end = true ->
  match find_group r x with Some h => is_failed h | None => false end = true.
Proof.
  pose proof (find_group_grown x) as F.
  destruct (find_group s x), (find_group r x); try contradiction; [|discriminate].
  apply outcome_failed, F.
Qed.

Lemma failed_at_grown g : failed_at s g = true -> failed_at r g = true.
Proof.
  unfold failed_at. rewrite chain_grown. intros H. apply existsb_exists in H as (x & Hx & E).
  apply existsb_exists. exists x. split; [exact Hx|]. now apply failed_here_grown.
Qed.

Lemma held_grown g f : held L r g f = held L s g f.
Proof.
  unfold held. rewrite chain_grown. induction (chain s g) as [|x l IH]; cbn; [reflexivity|].
  now rewrite layer_facts_grown, IH.
Qed.

Lemma made_around_grown g x : made_around r g x = made_around s g x.
Proof. unfold made_around. rewrite chain_grown. apply existsb_ext; intros h. now rewrite made_of_grown. Qed.

Lemma posted_here_grown g a : posted_here s g a = true -> posted_here r g a = true.
Proof.
  unfold posted_here. intros H. apply existsb_exists in H as (z & Hz & E).
  apply existsb_exists. exists z. split; [|exact E]. apply posted_of_grown, Hz.
Qed.

Lemma store_at_grown g : incl (store_at s g) (store_at r g).
Proof.
  unfold store_at. rewrite chain_grown. intros e He. apply in_flat_map in He as (x & Hx & He).
  apply in_flat_map. exists x. split; [exact Hx|].
  destruct (layer_equations_grown x) as (new & E & _). rewrite E. apply in_or_app; now right.
Qed.

Lemma same_class_grown g a b : same_class s g a b = true -> same_class r g a b = true.
Proof.
  rewrite !in_class_same. unfold class_of. apply classes_grow. intros e He.
  rewrite class_iff. apply rt_step. left. apply in_map_iff. exists e. split; [reflexivity|]. now apply store_at_grown.
Qed.

Lemma same_member_grown g a b : same_member L s g a b = true -> same_member L r g a b = true.
Proof. unfold same_member; destruct (is_value L a && is_value L b); [apply same_class_grown|auto]. Qed.

(* Where no equation added is a decision, every decision is as it was. *)
Lemma decision_of_grown g x : (forall e, ok e -> forall y, decision_in L y e = None) -> decision_of L r g x = decision_of L s g x.
Proof.
  intros N. unfold decision_of. rewrite chain_grown.
  assert (D : forall h, flat_map (fun e => match decision_in L x e with Some w => [w] | None => [] end) (layer_equations r h)
                      = flat_map (fun e => match decision_in L x e with Some w => [w] | None => [] end) (layer_equations s h)).
  { intros h. destruct (layer_equations_grown h) as (new & -> & O). rewrite flat_map_app.
    rewrite (flat_map_nil_on _ new); [reflexivity|]. intros e He. now rewrite (N e (O e He)). }
  cbv zeta. rewrite (find_ext _ (fun h => match flat_map (fun e => match decision_in L x e with Some w => [w] | None => [] end)
                                                        (layer_equations s h) with [] => false | _ => true end))
    by (intros h; now rewrite D).
  destruct (find _ _) as [h|]; [|reflexivity]. now rewrite D.
Qed.

End Reads.

(* An item of a group grown is the grown group's, or the grown group
   failed. *)
Lemma group_items_grown ok h h' i : group_grown ok h h' -> In i (group_items h) ->
  In i (group_items h') \/ (is_failed h' = true /\ item_group i = Some (gid h)).
Proof.
  intros (A & B & C & D & E & (n & F & _) & M & P & O & J & K & Q & G & X) Hi.
  assert (Main : In i (match main h with Some o => [IMain (gid h) o (ends h)] | None => [] end) ->
                 In i (match main h' with Some o => [IMain (gid h) o (ends h')] | None => [] end) \/
                 (is_failed h' = true /\ item_group i = Some (gid h))).
  { intros Hm. destruct O as [[Mm Me]|[Mm|Mf]].
    - left. now rewrite Mm, Me.
    - rewrite Mm in Hm. destruct Hm.
    - right. split; [exact Mf|]. destruct (main h); [destruct Hm as [<-|[]]; reflexivity|destruct Hm]. }
  unfold group_items in Hi |- *. rewrite A, B, C, D, E, F, M, J, Q, X.
  destruct Hi as [Hi|Hi]; [left; now left|].
  repeat rewrite in_app_iff in Hi.
  destruct Hi as [Hi|[Hi|[Hi|[Hi|[Hi|[Hi|[Hi|[Hi|[Hi|Hi]]]]]]]]].
  - left; right; repeat rewrite in_app_iff; tauto.
  - left; right; repeat rewrite in_app_iff. right; left. rewrite map_app, in_app_iff; now right.
  - left; right; repeat rewrite in_app_iff; tauto.
  - left; right; repeat rewrite in_app_iff. do 3 right; left. apply in_map_iff in Hi as (a & <- & Ha). apply in_map, P, Ha.
  - destruct (Main Hi) as [H|H]; [left; right; repeat rewrite in_app_iff; tauto|right; exact H].
  - left; right; repeat rewrite in_app_iff; tauto.
  - left; right; repeat rewrite in_app_iff. do 6 right; left. apply in_map_iff in Hi as (e & <- & He). apply in_map, K, He.
  - left; right; repeat rewrite in_app_iff; tauto.
  - left; right; repeat rewrite in_app_iff. do 8 right; left. apply in_map_iff in Hi as (e & <- & He). apply in_map, G, He.
  - left; right; repeat rewrite in_app_iff; tauto.
Qed.

Lemma Forall2_partner {A B} (R : A -> B -> Prop) l1 l2 x : Forall2 R l1 l2 -> In x l1 -> exists y, In y l2 /\ R x y.
Proof.
  intros H; induction H as [|a b l1 l2 Hab _ IH]; intros Hx; [destruct Hx|].
  destruct Hx as [<-|Hx]; [now exists b; split; [left|]|].
  destruct (IH Hx) as (y & Hy & R'). exists y; split; [now right|exact R'].
Qed.

(* A group failed, where no two share its name. *)
Lemma failed_named s h : names_apart s -> In h (groups s) -> is_failed h = true -> failed_at s (gid h) = true.
Proof.
  intros D Hh F. unfold failed_at. apply existsb_exists. exists (gid h). split; [apply chain_has|].
  rewrite (fixpoint.lemmas.Covering.find_group_named s h D Hh). exact F.
Qed.

(* An item of a state grown is the grown state's, or inside a group the
   grown state failed. *)
Lemma items_grown ok s r i : names_apart s -> grown ok s r -> In i (items_of s) ->
  In i (items_of r) \/ exists g, item_group i = Some g /\ failed_at r g = true.
Proof.
  intros D (G & T & W & C & X & V & K & _) Hi. unfold items_of in Hi |- *. rewrite W, C, X, V, K.
  apply in_app_or in Hi as [Hi|Hi].
  - apply in_flat_map in Hi as (h & Hh & Hi). destruct (Forall2_partner _ _ _ h G Hh) as (h' & Hh' & Gh).
    destruct (group_items_grown ok h h' i Gh Hi) as [Hi'|[F Ig]].
    + left. apply in_or_app; left. apply in_flat_map. now exists h'.
    + right. exists (gid h). split; [exact Ig|]. rewrite <- (proj1 Gh).
      apply failed_named; [exact (names_apart_grown ok s r G D)|exact Hh'|exact F].
  - left. apply in_or_app; right. apply in_app_or in Hi as [Hi|Hi]; apply in_or_app; [left|now right].
    apply in_map_iff in Hi as (u & <- & Hu). apply in_map, T, Hu.
Qed.

Lemma holds_task_grown ok s r t : grown ok s r -> holds_task L s t -> holds_task L r t.
Proof.
  intros Hg H. pose proof Hg as (G & T & _). unfold holds_task, holds_task_here in *.
  destruct (joined_by t) as [[a b]|].
  - destruct H as [H|(t' & a' & b' & Ht' & J & Eg & E)]; [left; now apply (same_class_grown ok s r G)|right].
    exists t', a', b'. split; [now apply T|]. split; [exact J|]. split; [exact Eg|].
    apply orb_true_iff in E as [E|E]; apply orb_true_iff; [left|right]; apply andb_prop in E as [E1 E2];
      apply andb_true_intro; split; now apply (same_member_grown ok s r G).
  - destruct H as (u & Hu & A). exists u. split; [now apply T|exact A].
Qed.

(* Every read `covered` makes rises, where every decision stays. *)
Lemma covered_grown ok s r j : names_apart s -> grown ok s r ->
  (forall g x w, decision_of L s g x = Some w -> decision_of L r g x = Some w) ->
  covered L s j -> covered L r j.
Proof.
  intros D Hg Dec [(g & Ig & F)|H]; pose proof Hg as (G & _).
  - left. exists g. split; [exact Ig|]. now apply (failed_at_grown ok s r G).
  - destruct j; cbn -[In held decision_of same_class decided_side items_of made_around posted_around] in H;
      try (destruct (items_grown ok s r _ D Hg H) as [H'|(fg & Ifg & Ffg)]; [right; exact H'|left; exists fg; split; assumption]);
      right; cbn -[In held decision_of same_class decided_side items_of made_around posted_around].
    + now apply (holds_task_grown ok s r).
    + exact I.
    + destruct H as (w & Hw & J). exists w. now rewrite (held_grown ok s r G).
    + destruct (by_rule e); [destruct (decided_side L e) as [[x v]|]|]; [now apply Dec|now apply (same_class_grown ok s r G)..].
    + now rewrite (made_around_grown ok s r G).
    + destruct a; [now apply (posted_here_grown ok s r G)|exact I].
Qed.
End Grown.

(* ------------------------------------------------------------ what the meeting does *)

Section Meeting.
Variable L : language.

Lemma Forall2_map_r {A} (R : A -> A -> Prop) (m : A -> A) l : (forall x, In x l -> R x (m x)) -> Forall2 R l (map m l).
Proof. induction l as [|a l IH]; intros H; constructor; [apply H; now left|apply IH; intros; apply H; now right]. Qed.

(* An edit of a group that grows it, where no two groups share its name. *)
Lemma edit_grown ok s g f : names_apart s -> (forall h, find_group s g = Some h -> group_grown ok h (f h)) ->
  grown ok s (edit_group s g f).
Proof.
  intros D Hf. unfold edit_group. destruct (find_group s g) as [h|] eqn:F; [|apply grown_refl].
  destruct (find_group_some s g h F) as [Hh _]. specialize (Hf h eq_refl).
  split; [|repeat split; try reflexivity; apply incl_refl].
  cbn. apply Forall2_map_r. intros x Hx.
  destruct (same_path (gid x) (gid (f h))) eqn:E; [|apply group_grown_refl].
  apply same_path_eq in E. rewrite (proj1 Hf) in E. now rewrite (names_apart_one s x h D Hx Hh E).
Qed.

Lemma add_equation_grown ok s g e : names_apart s -> ok e -> grown ok s (add_equation s g e).
Proof.
  intros D O. apply edit_grown; [exact D|]. intros h _.
  repeat split; try reflexivity; [|apply incl_refl|left; split; reflexivity|apply incl_refl | apply incl_refl]. exists [e]. split; [reflexivity|]. intros e' [<-|[]]; exact O.
Qed.

Lemma posting_grown ok s g a : names_apart s -> grown ok s (posting s g a).
Proof.
  intros D. apply edit_grown; [exact D|]. intros h _.
  repeat split; try reflexivity; [|apply incl_tl, incl_refl|left; split; reflexivity|apply incl_refl | apply incl_refl]. exists []. split; [reflexivity|intros _ []].
Qed.

(* A conflict met fails the attempt it is in, or, explaining, is kept
   there. *)
Lemma met_conflict_grown ok s g c on : names_apart s -> grown ok s (met_conflict s g c on).
Proof.
  intros D. unfold met_conflict. destruct (explained s g); cbv zeta; apply edit_grown; try exact D; intros h _.
  - repeat split; try reflexivity; [| apply incl_refl | left; split; reflexivity | apply incl_tl, incl_refl | apply incl_refl].
    exists []. split; [reflexivity|intros _ []].
  - unfold failed_by.
    destruct (mode_of s); [|destruct (for_hole h)].
    all: repeat split; try reflexivity; try apply incl_refl; try (right; right; reflexivity); try (apply incl_tl, incl_refl).
    all: exists []; split; [reflexivity|intros _ []].
Qed.

Lemma equation_task_grown ok s g by_ a b : names_apart s -> grown ok s (equation_task L s g by_ a b).
Proof.
  intros D. unfold equation_task. destruct (oriented L a b) as [x y].
  destruct (_ || _); [apply grown_refl|]. eapply grown_trans; [now apply posting_grown|].
  destruct (unmatched L x y && _).
  { apply met_conflict_grown. exact (names_apart_grown _ _ _ (proj1 (posting_grown ok s g (Equated x y) D)) D). }
  split; [apply Forall2_grown_refl|]. repeat split; try reflexivity. apply incl_tl, incl_refl.
Qed.

Lemma fold_grown {A} ok (F : state -> A -> state) l a :
  (forall s' x, names_apart s' -> grown ok s' (F s' x)) -> names_apart a -> grown ok a (fold_left F l a).
Proof.
  intros HF; revert a; induction l as [|x l IH]; intros a D; [apply grown_refl|].
  cbn. pose proof (HF a x D) as H1. eapply grown_trans; [exact H1|]. apply IH.
  exact (names_apart_grown _ _ _ (proj1 H1) D).
Qed.

(* Past the equality it adds, `equate` only grows the state. *)
Lemma equate_added m :
  (forall s g by_ c1 c2, names_apart s -> grown not_rule s (meet L m s g by_ c1 c2)) ->
  forall s g by0 kept br a b, (same_class s g a b && negb br) = false -> names_apart s ->
    grown not_rule (add_equation s g (Equality a b (told_from (meeting L s g by0 a b)) br)) (equate L (S m) s g by0 kept br a b).
Proof.
  intros IHm s g by0 kept br a b E D. cbn [equate]. rewrite E.
  set (by_ := meeting L s g by0 a b). set (e := Equality a b (told_from by_) br).
  assert (D1 : names_apart (add_equation s g e)) by (apply names_apart_edit; [reflexivity|exact D]).
  match goal with |- grown _ _ (fold_left ?F ?l ?s2) =>
    assert (H2 : grown not_rule (add_equation s g e) s2) end.
  { match goal with |- grown _ _ (if ?c then _ else _) => destruct c end; [apply grown_refl|now apply IHm]. }
  eapply grown_trans; [exact H2|]. apply fold_grown; [|exact (names_apart_grown _ _ _ (proj1 H2) D1)].
  intros s' h D'. match goal with |- grown _ _ (if ?c then _ else _) => destruct c end; [now apply IHm|apply grown_refl].
Qed.

(* A group's body answers, where the group has no outcome yet. *)
Lemma with_main_grown ok s g h r e : names_apart s -> find_group s g = Some h -> main h = None ->
  grown ok s (set_group s (with_main h r e)).
Proof.
  intros D F M. replace (set_group s (with_main h r e)) with (edit_group s g (fun k => with_main k r e))
    by (unfold edit_group; now rewrite F).
  apply edit_grown; [exact D|]. intros k Fk. rewrite F in Fk. injection Fk as <-.
  repeat split; try reflexivity; [| apply incl_refl | right; left; exact M | apply incl_refl | apply incl_refl]. exists []. split; [reflexivity|intros _ []].
Qed.

(* The equation told by rule, at the top. *)
Definition told_by_rule s g by0 (a b : value) : state :=
  add_equation s g (Equality a b (told_from (meeting L s g by0 a b)) true).

Lemma meeting_grown n :
  (forall s g by0 kept br a b, names_apart s ->
     grown not_rule s (equate L n s g by0 kept br a b) \/
     (br = true /\ grown not_rule (told_by_rule s g by0 a b) (equate L n s g by0 kept br a b))) /\
  (forall s g by_ c1 c2, names_apart s -> grown not_rule s (meet L n s g by_ c1 c2)) /\
  (forall s g by_ a b, names_apart s -> grown not_rule s (meet_one L n s g by_ a b)).
Proof.
  induction n as [|m [IHe [IHm IHo]]]; (split; [|split]).
  - intros s g by0 kept br a b D; left; cbn [equate].
    destruct (_ && _); [|now apply equation_task_grown].
    destruct (existsb _ _); [destruct (mode_of s); [apply grown_refl|now apply add_equation_grown]|].
    eapply grown_trans; [apply (add_equation_grown not_rule s g (Equality a b (told_from (meeting L s g by0 a b)) false) D); reflexivity|].
    apply equation_task_grown. apply names_apart_edit; [reflexivity|exact D].
  - intros s g by_ c1 c2 D; cbn [meet].
    destruct (canonical L (values_in L c1)), (canonical L (values_in L c2)); first [now apply equation_task_grown|apply grown_refl].
  - intros s g by_ a b D; cbn [meet_one]. now apply equation_task_grown.
  - intros s g by0 kept br a b D. destruct (same_class s g a b && negb br) eqn:E.
    + left; cbn [equate]. rewrite E.
      destruct (existsb _ _); [destruct (mode_of s); [apply grown_refl|now apply add_equation_grown]|].
      assert (D1 : names_apart (add_equation s g (Equality a b (told_from (meeting L s g by0 a b)) false)))
        by (apply names_apart_edit; [reflexivity|exact D]).
      eapply grown_trans; [apply (add_equation_grown not_rule s g (Equality a b (told_from (meeting L s g by0 a b)) false) D); reflexivity|].
      destruct (_ || _); [apply grown_refl|now apply IHm].
    + pose proof (equate_added m IHm s g by0 kept br a b E D) as R.
      destruct br; [right; split; [reflexivity|exact R]|left].
      eapply grown_trans; [|exact R]. apply add_equation_grown; [exact D|reflexivity].
  - intros s g by_ c1 c2 D; cbn [meet].
    assert (H1 : grown not_rule s (match canonical L (values_in L c1), canonical L (values_in L c2) with
                                   | Some x, Some y => meet_one L m s g by_ x y | _, _ => s end)).
    { destruct (canonical L (values_in L c1)), (canonical L (values_in L c2)); first [now apply IHo|apply grown_refl]. }
    revert H1; generalize (match canonical L (values_in L c1), canonical L (values_in L c2) with
                           | Some x, Some y => meet_one L m s g by_ x y | _, _ => s end); intros r H1.
    pose proof (names_apart_grown _ _ _ (proj1 H1) D) as Dr.
    repeat match goal with |- context [match ?z with _ => _ end] => destruct z end; try exact H1;
      (eapply grown_trans; [exact H1|]; now apply equation_task_grown).
  - intros s g by_ a b D; cbn [meet_one]. destruct (oriented L a b) as [x y].
    destruct (_ || _); [apply grown_refl|]. destruct (taken_apart L x y) as [pairs|]; [|now apply equation_task_grown].
    match goal with |- grown _ _ (if _ then _ else ?r) =>
      assert (Hr : grown not_rule s r) by
        (eapply grown_trans; [now apply posting_grown|];
         apply fold_grown; [|apply names_apart_edit; [reflexivity|exact D]];
         intros s' p D'; destruct (IHe s' g by_ None false (fst p) (snd p) D') as [H|[H _]]; [exact H|discriminate H]) end.
    destruct (heads_apart L x y); [|exact Hr].
    eapply grown_trans; [exact Hr|].
    split; [apply Forall2_grown_refl|]. repeat split; try reflexivity. apply incl_tl, incl_refl.
Qed.
End Meeting.

(* ------------------------------------------------------------ a decision added *)

Lemma hole_eqb_true x y : hole_eqb x y = true -> x = y.
Proof.
  revert y; induction x as [[b] d|x IH [h] i]; intros [[b'] d'|y [h'] i'] E; cbn in E; try discriminate.
  - apply andb_prop in E as [E1 E2]. apply Nat.eqb_eq in E1; subst.
    destruct d, d'; cbn in E2; try discriminate; apply Nat.eqb_eq in E2; now subst.
  - apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2]. apply Nat.eqb_eq in E2, E3; subst.
    now rewrite (IH y E1).
Qed.

(* A climb with less fuel is the start of one with more. *)
Lemma climb_prefix s k n g : k <= n -> exists rest, climb n s g = climb k s g ++ rest.
Proof.
  revert n g; induction k as [|k IH]; intros n g Hk.
  - destruct n; cbn; [now exists []|]. destruct (same_path _ _); eexists; reflexivity.
  - destruct n as [|n]; [lia|]. cbn [climb]. destruct (same_path _ _); [now exists []|].
    destruct (IH n (up_of s g)) as (rest & E); [lia|]. exists rest. now rewrite E.
Qed.

(* A climb that passes [g] goes on as a climb from [g]. *)
Lemma climb_split s n g' g : In g (climb n s g') -> exists P k, climb n s g' = P ++ climb k s g /\ ~ In g P /\ k <= n.
Proof.
  revert g'; induction n as [|n IH]; intros g' Hg.
  - destruct Hg as [<-|[]]. now exists [], 0.
  - destruct (list_eq_dec Nat.eq_dec g' g) as [<-|N]; [now exists [], (S n)|].
    revert Hg. cbn [climb]. destruct (same_path _ _); [intros [E|[]]; congruence|].
    intros [E|Hg]; [congruence|]. destruct (IH _ Hg) as (P & k & E & NP & Hk).
    exists (g' :: P), k. split; [now rewrite E|]. split; [intros [E'|E']; [congruence|contradiction]|lia].
Qed.

(* An edit changes the group it names alone. *)
Lemma find_group_edit s g f hh h : find_group s g = Some hh -> (forall k, gid (f k) = gid k) ->
  find_group (edit_group s g f) h = if same_path h g then Some (f hh) else find_group s h.
Proof.
  intros F Hf. unfold edit_group. rewrite F. destruct (find_group_some s g hh F) as [_ Eg].
  unfold set_group, find_group, with_groups; cbn [groups].
  rewrite (find_map (fun z => same_path (gid z) h) (fun z => if same_path (gid z) (gid (f hh)) then f hh else z)).
  2:{ intros z. destruct (same_path (gid z) (gid (f hh))) eqn:E; [|reflexivity].
      apply same_path_eq in E. now rewrite E. }
  fold (find_group s h). destruct (find_group s h) as [z|] eqn:Fz; cbn.
  - destruct (find_group_some s h z Fz) as [Hz Ez]. rewrite Hf, Eg, Ez.
    destruct (same_path h g); reflexivity.
  - destruct (same_path h g) eqn:E; [|reflexivity]. apply same_path_eq in E. subst h. congruence.
Qed.

Section Decision.
Variable L : language.

Let decisions (s : state) x h := flat_map (fun e => match decision_in L x e with Some w => [w] | None => [] end) (layer_equations s h).
Let answer (s : state) x (l : list (list nat)) :=
  match find (fun h => match decisions s x h with [] => false | _ => true end) l with
  | Some h => match decisions s x h with w :: rest => if forallb (value_eqb w) rest then Some w else None | [] => None end
  | None => None
  end.

Lemma decision_answer s g x : decision_of L s g x = answer s x (chain s g).
Proof. reflexivity. Qed.

(* Two states that decide alike on every group of a list answer alike. *)
Lemma answer_alike s1 s2 x l : (forall h, In h l -> decisions s1 x h = decisions s2 x h) -> answer s1 x l = answer s2 x l.
Proof.
  intros H. unfold answer.
  assert (F : find (fun h => match decisions s1 x h with [] => false | _ => true end) l
            = find (fun h => match decisions s2 x h with [] => false | _ => true end) l).
  { induction l as [|a l IH]; cbn; [reflexivity|]. rewrite (H a (or_introl eq_refl)).
    destruct (decisions s2 x a); [apply IH; intros; apply H; now right|reflexivity]. }
  rewrite F. destruct (find (fun h => match decisions s2 x h with [] => false | _ => true end) l) as [h|] eqn:E; [|reflexivity].
  rewrite (H h (proj1 (find_some _ _ E))). reflexivity.
Qed.

Lemma answer_app s x l1 l2 : answer s x (l1 ++ l2) =
  match find (fun h => match decisions s x h with [] => false | _ => true end) l1 with
  | Some _ => answer s x l1 | None => answer s x l2 end.
Proof. unfold answer. rewrite find_app. now destruct (find _ l1). Qed.

(* A decision [e] of [x] added to [g]'s layer, where [g]'s view decides
   [x] none, leaves every view's decision of every hole as it was. *)
Lemma decision_added s g e x v g' y w : names_apart s -> decided_side L e = Some (x, v) -> by_rule e = true ->
  decision_of L s g x = None -> decision_of L s g' y = Some w -> decision_of L (add_equation s g e) g' y = Some w.
Proof.
  intros D Ds Br N H.
  destruct (find_group s g) as [hh|] eqn:F; [|unfold add_equation, edit_group; now rewrite F].
  set (s1 := add_equation s g e).
  assert (Gr : grown (fun _ => True) s s1) by (apply add_equation_grown; [exact D|exact I]).
  assert (Lq : forall h, layer_equations s1 h = if same_path h g then e :: layer_equations s h else layer_equations s h).
  { intros h. unfold layer_equations at 1. unfold s1, add_equation.
    rewrite (find_group_edit s g _ hh h F) by reflexivity. unfold layer_equations.
    destruct (same_path h g) eqn:E; [|reflexivity]. apply same_path_eq in E; subst h. now rewrite F. }
  assert (Ch : forall z, chain s1 z = chain s z) by (intros z; exact (chain_grown _ _ _ (proj1 Gr) z)).
  rewrite decision_answer, Ch. rewrite decision_answer in H, N.
  destruct (decision_in L y e) as [v'|] eqn:Dy.
  2:{ rewrite <- H. apply answer_alike. intros h _. unfold decisions. rewrite Lq.
      destruct (same_path h g); [|reflexivity]. cbn. now rewrite Dy. }
  (* [y] is [x] *)
  unfold decision_in in Dy. rewrite Br, Ds in Dy. destruct (hole_eqb y x) eqn:Hyx; [|discriminate].
  apply hole_eqb_true in Hyx; subst y.
  assert (Same : forall h, h <> g -> decisions s1 x h = decisions s x h).
  { intros h Hh. unfold decisions. rewrite Lq. destruct (same_path h g) eqn:E; [|reflexivity].
    apply same_path_eq in E. contradiction. }
  destruct (in_dec (list_eq_dec Nat.eq_dec) g (chain s g')) as [In_g|Out_g].
  2:{ rewrite <- H. apply answer_alike. intros h Hh. apply Same. intros ->. contradiction. }
  unfold chain in In_g, H |- *. destruct (climb_split s _ g' g In_g) as (P & k & E & NP & Hk). rewrite E in H |- *.
  rewrite answer_app in H |- *.
  assert (FP : find (fun h => match decisions s1 x h with [] => false | _ => true end) P
             = find (fun h => match decisions s x h with [] => false | _ => true end) P).
  { apply find_ext_in. intros h Hh. rewrite Same; [reflexivity|]. intros ->; contradiction. }
  rewrite FP. destruct (find _ P) as [h|] eqn:Fp.
  - rewrite <- H. apply answer_alike. intros h' Hh'. apply Same. intros ->; contradiction.
  - exfalso. destruct (climb_prefix s k (length (groups s)) g Hk) as (rest & Er).
    unfold chain in N. rewrite Er, answer_app in N.
    unfold answer in H, N. destruct (find _ (climb k s g)); [congruence|discriminate].
Qed.
End Decision.

(* An equality added to [g]'s layer joins its two sides in [g]'s view. *)
Lemma added_joins s g e : find_group s g <> None -> same_class (add_equation s g e) g (one e) (other e) = true.
Proof.
  intros F. destruct (find_group s g) as [hh|] eqn:Fg; [|contradiction].
  apply in_class_same. unfold class_of. apply class_iff. apply rt_step. left. apply in_map_iff. exists e. split; [reflexivity|].
  unfold store_at. apply in_flat_map. exists g. split; [apply chain_has|].
  unfold layer_equations, add_equation. rewrite (find_group_edit s g _ hh g Fg) by reflexivity.
  rewrite same_path_refl. now left.
Qed.
