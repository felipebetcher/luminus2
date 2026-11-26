(* A run that is not explaining keeps no conflict (`running_keeps_none`,
   Engine.v), and every step keeps it so (`steps_keep_none`).

   Only the explanation keeps a conflict in a group (`met_conflict`,
   `explained`). Everything else that writes a group's kept conflicts
   joins those of groups that keep none: `keep` the kept group's and the
   group's around, `cleared` what it reads through the groups it clears,
   which keep none. A new group keeps none, and a trial sets aside groups
   of the state and gives back what it set aside. So the proof follows
   each step down to the edits of the groups it makes.

   So a well-formed running state covers what it holds
   (`covered_running`), by `covered_refl_given` (Covering.v).

   Cost: none; these are proofs. *)
From Stdlib Require Import List Bool.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.lemmas.Foundations fixpoint.lemmas.General.
From Proof Require fixpoint.lemmas.Covering.
Import ListNotations.

(* The state a step answers, kept as it is written: `injection` would
   unfold it. *)
Ltac take E := cbv zeta in E; match type of E with Some ?X = Some ?Y => let H := fresh in assert (H : Y = X) by congruence; subst Y end.

Section KeepsNone.
Variable L : language.

(* Running, no group and nothing set aside keeps a conflict. *)
Definition calm (s : state) : Prop :=
  mode_of s = Running /\ (forall h, In h (groups s) -> met_here h = []) /\
  (forall e, In e (aside s) -> aside_keeps_none e = true).

Lemma group_keeps_none_iff h : group_keeps_none h = true <-> met_here h = [].
Proof. unfold group_keeps_none. destruct (met_here h); split; easy. Qed.

Lemma saved_keeps_none_iff ts gs ws cs xs :
  saved_keeps_none (Saved ts gs ws cs xs) = true <->
  (forall h, In h gs -> met_here h = []) /\ (forall e, In e xs -> aside_keeps_none e = true).
Proof.
  cbn [saved_keeps_none]. rewrite andb_true_iff, forallb_forall.
  assert (A : forall l, (fix all (l : list set_aside) : bool :=
                          match l with [] => true | Aside _ w :: rest => saved_keeps_none w && all rest end) l
                      = forallb aside_keeps_none l).
  { induction l as [|[x w] l IH]; cbn; [reflexivity|]. now rewrite IH. }
  rewrite A, forallb_forall. split; intros [H1 H2]; split; try exact H2; intros h Hh; apply group_keeps_none_iff; auto.
Qed.

Lemma calm_iff s : mode_of s = Running -> running_keeps_none s = true <-> calm s.
Proof.
  intros Hm. unfold running_keeps_none, calm. rewrite Hm, andb_true_iff, !forallb_forall.
  split.
  - intros [H1 H2]. split; [reflexivity|]. split; [|exact H2]. intros h Hh. apply group_keeps_none_iff, H1, Hh.
  - intros (_ & H1 & H2). split; [|exact H2]. intros h Hh. apply group_keeps_none_iff, H1, Hh.
Qed.

(* ------------------------------------------------------------ the edits *)

Lemma calm_from s r : calm s -> mode_of r = Running ->
  (forall h, In h (groups r) -> In h (groups s) \/ met_here h = []) ->
  (forall e, In e (aside r) -> In e (aside s) \/ aside_keeps_none e = true) -> calm r.
Proof.
  intros (_ & G & X) M Gr Xr. split; [exact M|]. split.
  - intros h Hh. destruct (Gr h Hh) as [H|H]; [exact (G h H)|exact H].
  - intros e He. destruct (Xr e He) as [H|H]; [exact (X e H)|exact H].
Qed.

Lemma calm_edit s g f : calm s -> (forall h, met_here h = [] -> met_here (f h) = []) -> calm (edit_group s g f).
Proof.
  intros C F. unfold edit_group. destruct (find_group s g) as [h|] eqn:E; [|exact C].
  destruct (find_group_some s g h E) as [Hh _].
  apply (calm_from s); [exact C|apply C| |intros e He; now left].
  intros k Hk. cbn in Hk. apply in_map_iff in Hk as (x & <- & Hx).
  destruct (same_path _ _); [right; apply F, (proj1 (proj2 C)), Hh|now left].
Qed.

Lemma calm_set_group s h : calm s -> met_here h = [] -> calm (set_group s h).
Proof.
  intros C M. apply (calm_from s); [exact C|apply C| |intros e He; now left].
  intros k Hk. cbn in Hk. apply in_map_iff in Hk as (x & <- & Hx).
  destruct (same_path _ _); [now right|now left].
Qed.

Lemma calm_fold {A} (F : state -> A -> state) l a : (forall s x, calm s -> calm (F s x)) -> calm a -> calm (fold_left F l a).
Proof. intros H; revert a; induction l as [|x l IH]; intros a C; [exact C|]. cbn. apply IH, H, C. Qed.

Lemma calm_tasks s ts : calm s -> calm (with_tasks s ts).
Proof. exact (fun C => C). Qed.
Lemma calm_replace s i ts : calm s -> calm (replace s i ts).
Proof. exact (fun C => C). Qed.
Lemma calm_awaiting s ws : calm s -> calm (with_awaiting s ws).
Proof. exact (fun C => C). Qed.
Lemma calm_choices s cs : calm s -> calm (with_choices s cs).
Proof. exact (fun C => C). Qed.
Lemma calm_verdicts s v : calm s -> calm (with_verdicts s v).
Proof. exact (fun C => C). Qed.
Lemma calm_fault s f : calm s -> calm (with_fault s f).
Proof. intros (M & G & _). split; [exact M|]. split; [exact G|intros _ []]. Qed.

Lemma calm_made_in s g x : calm s -> calm (made_in s g x).
Proof.
  intros C. apply calm_edit; [exact C|]. intros h M. cbn. destruct (existsb _ _); exact M.
Qed.
Lemma calm_posting s g a : calm s -> calm (posting s g a).
Proof. intros C. now apply calm_edit. Qed.
Lemma calm_add_equation s g e : calm s -> calm (add_equation s g e).
Proof. intros C. now apply calm_edit. Qed.

Lemma calm_resume s g r at_ : calm s -> calm (resume s g r at_).
Proof. intros C. unfold resume. destruct (find _ _) as [[[? ?] ?]|]; exact C. Qed.

Lemma calm_rehomed s g n : calm s -> calm (rehomed s g n).
Proof.
  intros C. apply (calm_from s); [exact C|apply C| |intros e He; now left].
  intros k Hk. cbn in Hk. apply in_map_iff in Hk as (x & <- & Hx). right. exact (proj1 (proj2 C) x Hx).
Qed.

(* ------------------------------------------------------------ the tell *)

Lemma calm_explained s g : calm s -> explained s g = false.
Proof. intros (M & _). unfold explained. now rewrite M. Qed.

Lemma calm_met_conflict s g c on : calm s -> calm (met_conflict s g c on).
Proof.
  intros C. unfold met_conflict. rewrite (calm_explained s g C).
  apply calm_edit; [exact C|]. intros h M. now rewrite failed_by_met_here.
Qed.

Lemma calm_equation_task s g by_ a b : calm s -> calm (equation_task L s g by_ a b).
Proof.
  intros C. unfold equation_task. destruct (oriented L a b). destruct (_ || _); [exact C|].
  destruct (_ && _); [apply calm_met_conflict|]; now apply calm_posting.
Qed.

Lemma calm_meeting n :
  (forall s g by0 kept br a b, calm s -> calm (equate L n s g by0 kept br a b)) /\
  (forall s g by_ c1 c2, calm s -> calm (meet L n s g by_ c1 c2)) /\
  (forall s g by_ a b, calm s -> calm (meet_one L n s g by_ a b)).
Proof.
  induction n as [|m [IHe [IHm IHo]]]; (split; [|split]).
  - intros s g by0 kept br a b C; cbn [equate].
    destruct (_ && _); [|now apply calm_equation_task].
    destruct (existsb _ _); [destruct (mode_of s); [exact C|now apply calm_add_equation]|].
    apply calm_equation_task, calm_add_equation, C.
  - intros s g by_ c1 c2 C; cbn [meet].
    destruct (canonical L (values_in L c1)), (canonical L (values_in L c2)); first [now apply calm_equation_task|exact C].
  - intros; cbn [meet_one]; now apply calm_equation_task.
  - intros s g by0 kept br a b C; cbn [equate].
    destruct (_ && _).
    { destruct (existsb _ _); [destruct (mode_of s); [exact C|now apply calm_add_equation]|].
      destruct (_ || _); [now apply calm_add_equation|apply IHm, calm_add_equation, C]. }
    apply calm_fold; [intros s' h C'; destruct (_ && _ && _ && _); [now apply IHm|exact C']|].
    destruct (_ || _); [now apply calm_add_equation|apply IHm, calm_add_equation, C].
  - intros s g by_ c1 c2 C; cbn [meet].
    assert (C1 : calm (match canonical L (values_in L c1), canonical L (values_in L c2) with
                       | Some x, Some y => meet_one L m s g by_ x y | _, _ => s end)).
    { destruct (canonical L (values_in L c1)), (canonical L (values_in L c2)); first [now apply IHo|exact C]. }
    revert C1; generalize (match canonical L (values_in L c1), canonical L (values_in L c2) with
                           | Some x, Some y => meet_one L m s g by_ x y | _, _ => s end); intros r C1.
    repeat match goal with |- context [match ?z with _ => _ end] => destruct z end; try exact C1;
      now apply calm_equation_task.
  - intros s g by_ a b C; cbn [meet_one]. destruct (oriented L a b) as [x y].
    destruct (_ || _); [exact C|]. destruct (taken_apart L x y); [|now apply calm_equation_task].
    match goal with |- calm (if _ then _ else ?r) =>
      assert (Cr : calm r) by (apply calm_fold; [intros s' p C'; now apply IHe|]; now apply calm_posting) end.
    destruct (heads_apart L x y); [now apply calm_tasks|exact Cr].
Qed.

Lemma calm_equated s g by0 kept br a b : calm s -> calm (equated L s g by0 kept br a b).
Proof. apply (proj1 (calm_meeting _)). Qed.
Lemma calm_tell s g from a b : calm s -> calm (tell L s g from a b).
Proof. apply calm_equated. Qed.

(* ------------------------------------------------------------ conflicts *)

Lemma calm_two_decisions s g x : calm s -> calm (two_decisions L s g x).
Proof. intros C. unfold two_decisions. now apply calm_met_conflict. Qed.

Lemma calm_decided_in s g by_ kept x v : calm s -> calm (decided_in L s g by_ kept x v).
Proof.
  intros C. pose proof (proj1 C) as M. unfold decided_in. cbv zeta. rewrite M.
  destruct (marked_as _ _ _ _); [exact C|]. destruct (decision_of L s g _) as [w|].
  - destruct (value_eqb w v); [exact C|now apply calm_two_decisions].
  - apply calm_equated, calm_fold; [intros s' h C'; now apply calm_two_decisions|exact C].
Qed.

(* ------------------------------------------------------------ facts *)

Lemma calm_fact_tell_in s g f v : calm s -> calm (fact_tell_in s g f v).
Proof. intros C. now apply calm_edit. Qed.

Lemma calm_clashed s g f from : calm s -> calm (clashed s g f from).
Proof.
  intros C. unfold clashed. cbv zeta. rewrite (calm_explained s g C). now apply calm_met_conflict.
Qed.

Lemma calm_told_in s g f v s' : calm s -> told_in L s g f v = Some s' -> calm s'.
Proof.
  intros C E. unfold told_in in E. destruct (marked _ _ _).
  - take E. rewrite (calm_explained s g C). exact C.
  - destruct (negb _); [discriminate|]. take E.
    apply calm_fold; [intros s1 h C1; destruct (_ && _ && _ && _); [now apply calm_clashed|exact C1]|].
    destruct (assoc fact_eqb (layer_facts s g) f) as [o|]; [destruct (join L f _ _)|]; try exact C; now apply calm_fact_tell_in.
Qed.

(* ------------------------------------------------------------ a group's end *)

Lemma resolved_none s h : calm s -> resolved_here L s h = [].
Proof.
  intros C. unfold resolved_here, merged_entries. destruct (find_group s h) as [k|] eqn:E; [|reflexivity].
  rewrite (proj1 (proj2 C) k (proj1 (find_group_some s h k E))). reflexivity.
Qed.

Lemma calm_cleared s g : calm s -> calm (cleared L s g).
Proof.
  intros C. unfold cleared. cbv zeta.
  rewrite (flat_map_nil_on _ (groups s)) by (intros h _; destruct (within _ _ _); [apply resolved_none, C|reflexivity]).
  apply (calm_from s); [exact C|apply C| |].
  - intros k Hk. cbn in Hk. apply in_map_iff in Hk as (x & <- & Hx). apply filter_In in Hx as [Hx _].
    right. destruct (_ && _); cbn; exact (proj1 (proj2 C) x Hx).
  - intros e He. cbn in He. apply filter_In in He as [He _]. now left.
Qed.

(* ------------------------------------------------------------ keeping a group *)

Lemma calm_kept_equation s u g e : calm s -> calm (kept_equation L s u g e).
Proof.
  intros C. unfold kept_equation. destruct (by_rule e); [|now apply calm_equated].
  destruct (decided_side L e) as [[x v]|]; [|exact C].
  destruct x as [b [w|w]|]; try (destruct (decision_of L s u _); [exact C|now apply calm_equated]).
  now apply calm_decided_in.
Qed.

Lemma calm_kept_marks s u g : calm s -> calm (kept_marks s u g).
Proof. intros C. now apply calm_edit. Qed.

Lemma calm_join_into s u g s1 : calm s -> join_into L s u g = inl s1 -> calm s1.
Proof.
  intros C E. unfold join_into in E.
  assert (F : forall l, match fold_right (fun e acc => match acc with
                                                      | inr x => inr x
                                                      | inl s' => let '(f, v) := e in match told_in L s' u f v with Some s'' => inl s'' | None => inr (f, v) end
                                                      end) (inl s) l with inl s' => calm s' | inr _ => True end).
  { induction l as [|[f v] l IH]; [exact C|]. cbn. destruct (fold_right _ _ l) as [s'|x]; [|exact I].
    destruct (told_in L s' u f v) as [s''|] eqn:T; [exact (calm_told_in s' u f v s'' IH T)|exact I]. }
  specialize (F (rev (first_each (layer_facts s g)))).
  destruct (fold_right _ _ _) as [s'|x]; [|discriminate]. injection E as <-.
  apply calm_fold; [intros; now apply calm_kept_equation|]. now apply calm_kept_marks.
Qed.

Lemma calm_fold_in {A} (F : state -> A -> state) l a : (forall s x, In x l -> calm s -> calm (F s x)) -> calm a -> calm (fold_left F l a).
Proof. intros H; revert a; induction l as [|x l IH]; intros a C; [exact C|]. cbn. apply IH; [intros; apply H; [now right|assumption]|apply H; [now left|exact C]]. Qed.

(* A group given back is told its own layer again. *)
Lemma calm_given_back s h : calm s -> met_here h = [] -> calm (given_back L s h).
Proof.
  intros C K. unfold given_back.
  assert (C0 : calm (set_group s (with_equations (with_facts h []) []))) by (apply calm_set_group; [exact C|exact K]).
  assert (F : forall l, match fold_right (fun e acc => match acc with
                                                      | inr x => inr x
                                                      | inl s' => let '(f, v) := e in match told_in L s' (gid h) f v with Some s'' => inl s'' | None => inr (f, v) end
                                                      end) (inl (set_group s (with_equations (with_facts h []) []))) l
                     with inl s' => calm s' | inr _ => True end).
  { induction l as [|[f v] l IH]; [exact C0|]. cbn. destruct (fold_right _ _ l) as [s'|x]; [|exact I].
    destruct (told_in L s' (gid h) f v) as [s''|] eqn:T; [exact (calm_told_in s' (gid h) f v s'' IH T)|exact I]. }
  specialize (F (rev (first_each (facts h)))).
  destruct (fold_right _ _ _) as [s'|[f w]]; [|now apply calm_clashed].
  apply calm_fold; [intros; now apply calm_kept_equation|exact F].
Qed.

Lemma calm_ended s g r : calm s -> calm (ended L s g r).
Proof.
  intros C. unfold ended. cbv zeta. apply calm_resume.
  assert (C1 : calm (match kind_at s g with OfBlock b => with_verdicts (cleared L s g) ((b, r) :: verdicts (cleared L s g)) | _ => cleared L s g end))
    by (destruct (kind_at s g); apply calm_cleared, C).
  revert C1. generalize (match kind_at s g with OfBlock b => with_verdicts (cleared L s g) ((b, r) :: verdicts (cleared L s g)) | _ => cleared L s g end).
  intros s1 C1. destruct (find _ (aside s)) as [[n [ts gs ws cs xs]]|] eqn:E; [|exact C1].
  pose proof (proj2 (proj2 C) _ (proj1 (find_some _ _ E))) as K.
  change (saved_keeps_none (Saved ts gs ws cs xs) = true) in K.
  apply saved_keeps_none_iff in K as [Kg Kx].
  apply calm_fold_in.
  - intros s' x Hx C'. apply calm_given_back; [exact C'|]. unfold outside_in in Hx.
    apply in_flat_map in Hx as (d & _ & Hx). apply filter_In in Hx as [Hx _]. exact (Kg x Hx).
  - split; [apply C1|]. split.
    + intros h Hh. cbn in Hh. apply in_app_or in Hh as [Hh|Hh]; [exact (Kg h Hh)|exact (proj1 (proj2 C1) h Hh)].
    + intros e He. cbn in He. apply in_app_or in He as [He|He]; [exact (Kx e He)|exact (proj2 (proj2 C1) e He)].
Qed.

Lemma calm_drop s g : calm s -> calm (drop L s g).
Proof. apply calm_ended. Qed.

Lemma calm_keep s g v : calm s -> calm (keep L s g v).
Proof.
  intros C. unfold keep. destruct (join_into L s (up_of s g) g) as [s1|[f w]] eqn:J; [|now apply calm_clashed].
  pose proof (calm_join_into s _ g s1 C J) as C1. cbv zeta. apply calm_resume.
  assert (K : (match find_group s g with Some k => met_here k | None => [] end) = []).
  { destruct (find_group s g) as [k|] eqn:E; [exact (proj1 (proj2 C) k (proj1 (find_group_some s g k E)))|reflexivity]. }
  match goal with |- context [edit_group s1 (up_of s g) ?F] =>
    assert (C2 : calm (edit_group s1 (up_of s g) F)) by (apply calm_edit; [exact C1|intros h M; cbn; now rewrite K, M]) end.
  assert (C3 := calm_rehomed _ g (up_of s g) (calm_fold _ (made_of s g) _ (fun s' x C' => calm_made_in s' (up_of s g) x C') C2)).
  apply (calm_from _ _ C3); [apply C3| |].
  - intros h Hh. cbn in Hh. apply filter_In in Hh as [Hh _]. now left.
  - intros e He. cbn in He. apply filter_In in He as [He _]. now left.
Qed.

Lemma calm_leave s g b r : calm s -> calm (leave L s g b r).
Proof.
  intros C. unfold leave. destruct r as [v| |]; [|now apply calm_ended..]. cbv zeta.
  match goal with |- calm (match fold_left ?F0 ?l0 ?a0 with _ => _ end) =>
    assert (H : forall l a, match a with inl s' => calm s' | inr _ => True end ->
                       match fold_left F0 l a with inl s' => calm s' | inr _ => True end);
    [|specialize (H l0 a0 (calm_cleared s g C)); destruct (fold_left F0 l0 a0) as [s1|[f t]];
      [now apply calm_verdicts|now apply calm_clashed]] end.
  intros l; induction l as [|[f t] l IH]; intros a Ha; [exact Ha|]. cbn. apply IH.
  destruct a as [s'|x]; [|exact I]. destruct (told_in L s' [] f _) as [s''|] eqn:T; [exact (calm_told_in s' [] f _ s'' Ha T)|exact I].
Qed.

(* ------------------------------------------------------------ opening groups *)

Lemma calm_opened_trial s g n a body waiting : calm s -> calm (opened_trial L s g n a body waiting).
Proof.
  intros C. unfold opened_trial. cbv zeta. pose proof (calm_rehomed s g n C) as C1.
  split; [apply C|]. split.
  - intros h [<-|Hh]; [reflexivity|exact (proj1 (proj2 C1) h Hh)].
  - intros e [<-|He]; [|exact (proj2 (proj2 C1) e He)].
    cbn [aside_keeps_none]. apply saved_keeps_none_iff. split.
    + intros h Hh. apply filter_In in Hh as [Hh _]. exact (proj1 (proj2 C) h Hh).
    + intros e' He'. apply filter_In in He' as [He' _]. exact (proj2 (proj2 C) e' He').
Qed.

Lemma calm_open_trial s i t a : calm s -> calm (open_trial L s i t a).
Proof. intros C. apply calm_opened_trial, calm_replace, C. Qed.

Lemma calm_start_choice s c a : calm s -> calm (start_choice L s c a).
Proof. intros C. apply calm_tasks, C. Qed.

Lemma calm_open_candidate s i t body k a : calm s -> calm (open_candidate L s i t body k a).
Proof. intros C. apply calm_opened_trial, calm_replace, C. Qed.

Lemma calm_again s g q y start : calm s -> calm (again L s g q y start).
Proof.
  intros C. pose proof (calm_cleared s g C) as C1. unfold again. cbv zeta.
  split; [apply C1|]. split; [intros h [<-|Hh]; [reflexivity|exact (proj1 (proj2 C1) h Hh)]|exact (proj2 (proj2 C1))].
Qed.

Lemma calm_enter_rule s i t q k : calm s -> calm (enter_rule L s i t q k).
Proof.
  intros C. unfold enter_rule. destruct (assoc _ _ _) as [[a|]|]; try exact C.
  destruct (assumption L q); [|exact C]. destruct (in_equation (stack t)); [exact C|]. cbv zeta.
  split; [apply C|]. split; [intros h [<-|Hh]; [reflexivity|exact (proj1 (proj2 C) h Hh)]|exact (proj2 (proj2 C))].
Qed.

Lemma calm_attempted s i t body k : calm s -> calm (attempted L s i t body k).
Proof.
  intros C. unfold attempted. cbv zeta.
  split; [apply C|]. split; [intros h [<-|Hh]; [reflexivity|exact (proj1 (proj2 C) h Hh)]|exact (proj2 (proj2 C))].
Qed.

(* ------------------------------------------------------------ the steps *)

Lemma calm_make_parts s g x h n : calm s -> calm (make_parts s g x h n).
Proof. intros C. unfold make_parts. cbv zeta. apply calm_fold; [|exact C]. intros s' k C'. apply calm_fold; [|exact C']. intros; now apply calm_made_in. Qed.

Lemma calm_read_head s g from x h n : calm s -> calm (read_head L s g from x h n).
Proof.
  intros C. unfold read_head. cbv zeta.
  destruct (same_class _ _ _ _); [exact C|]. now apply calm_tell, calm_make_parts.
Qed.

Lemma calm_made_by s i t x p : calm s -> calm (made_by s i t x p).
Proof. intros C. unfold made_by, kept_step. destruct (keeping _ _); [exact C|now apply calm_replace, calm_made_in]. Qed.

Lemma calm_fact_told s g from mine f v s1 : calm s -> fact_told L s g from mine f v = Some s1 -> calm s1.
Proof.
  intros C E. unfold fact_told in E. cbv zeta in E. destruct (takes_tell L s g f).
  - destruct (told_in L s g f _) as [s2|] eqn:T; take E; [exact (calm_told_in _ _ _ _ _ C T)|now apply calm_clashed].
  - destruct (negb mine); [take E; now apply calm_met_conflict|].
    destruct (held L s g f) as [w|]; [|discriminate].
    destruct (join L f _ v) as [u|]; [|take E; now apply calm_met_conflict].
    destruct (value_eqb u _); [take E; exact C|discriminate].
Qed.

Lemma calm_post_in s g a b deps : calm s -> calm (post_in L s g a b deps).
Proof. intros C. unfold post_in. destruct (posted_here _ _ _); [exact C|]. destruct (Nat.eqb _ _); exact (calm_posting s g _ C). Qed.

Lemma calm_given_up s g from r : calm s -> calm (given_up s g from r).
Proof. intros C. unfold given_up. destruct r; try exact C. destruct (explained s g); [now apply calm_met_conflict|exact C]. Qed.

Lemma calm_back_to s i t r : calm s -> calm (back_to L s i t r).
Proof.
  intros C. unfold back_to. destruct (stack t) as [|[] rest]; try exact C; try (destruct (round_end_of _ _ _ _); exact C).
  - destruct (find_group s g) as [h|] eqn:E; [|exact C]. destruct (is_failed h); [exact C|].
    apply calm_set_group; [exact C|]. exact (proj1 (proj2 C) h (proj1 (find_group_some s g h E))).
  - destruct (agrees L q a r); [exact C|now apply calm_met_conflict].
  - destruct r; [|destruct about; [now apply calm_fault|now apply calm_met_conflict]..].
    apply calm_fold; [intros s' e C'; destruct e;
      [now apply calm_equated|now apply calm_made_in|now apply calm_read_head
      |destruct (fact_told L s' _ _ _ _ _) eqn:T; [exact (calm_fact_told _ _ _ _ _ _ _ C' T)|exact C']
      |now apply calm_post_in|unfold decide; now apply calm_decided_in]|].
    now apply calm_tell.
  - destruct r; [exact C|now apply calm_met_conflict..].
  - now apply calm_leave, calm_given_up.
  - destruct r; [exact C|now apply calm_met_conflict..].
Qed.



Lemma calm_step_task s i t s' : calm s -> step_task L s i t = Some s' -> calm s'.
Proof.
  intros C E. unfold step_task in E. destruct (waits_for_ever _); [discriminate|]. destruct (ready_choice _ _); [discriminate|]. destruct (failed_at s (group_of t)); [discriminate|].
  destruct (program t) eqn:P; cbn zeta in E.
  - destruct (stack t) as [|[] rest]; try (take E; now apply calm_back_to); try discriminate.
    destruct (same_path _ _); [take E; now apply calm_back_to|discriminate].
  - take E. now apply calm_enter_rule.
  - take E. exact C.
  - destruct (read L s t) as [[p0 from0]|]; [take E; exact C|discriminate].
  - destruct (read L s t) as [[p0 from0]|]; [take E; exact C|discriminate].
  - destruct (frozen_read s t) as [[p0 from0]|]; [take E; exact C|].
    destruct (read L s t) as [[p0 from0]|], (head_read_of L s (group_of t) x) as [[w|h n]|]; try discriminate.
    + take E. exact C.
    + destruct (keeping _ _); take E; first [exact C|now apply calm_read_head].
  - destruct (read L s t) as [[p0 from0]|]; [take E; exact C|discriminate].
  - take E. now apply calm_made_by.
  - take E. now apply calm_made_by.
  - destruct (keeping _ _); [take E; exact C|].
    (destruct (holes_in L _ v) as [hs|]; [|take E; now apply calm_fault]);
      (destruct (forallb _ _); [|discriminate]); take E; now apply calm_equated.
  - destruct (fact_told L s _ _ _ _ _) as [s1|] eqn:T; [|discriminate].
    destruct (keeping _ _); take E; [exact C|exact (calm_fact_told _ _ _ _ _ _ _ C T)].
  - destruct (keeping _ _); [take E; exact C|].
    destruct (made_around _ _ _); [take E; now apply calm_decided_in|discriminate].
  - destruct (keeping _ _); take E; [exact C|now apply calm_post_in].
  - destruct (choosing L t); [discriminate|]. take E. now apply calm_attempted.
  - destruct (frozen_read s t) as [[p0 from0]|]; [take E; exact C|discriminate].
  - destruct (frozen_read s t) as [[p0 from0]|]; [take E; exact C|discriminate].
  - take E. exact C.
Qed.

Lemma calm_freeze s e : calm s -> calm (freeze L s e).
Proof.
  intros C. unfold freeze. destruct e as [y x]. destruct (find_group s y) as [h|] eqn:E, (frozen_now L s y x); try exact C.
  destruct (existsb _ _); [exact C|]. apply calm_set_group; [exact C|].
  exact (proj1 (proj2 C) h (proj1 (find_group_some s y h E))).
Qed.

Lemma calm_refuse_stuck s g gs : calm s -> calm (refuse_stuck L s g gs).
Proof.
  intros C. unfold refuse_stuck. cbv zeta. destruct (least _ _); [|exact C].
  apply calm_fold; [|now apply calm_tasks]. intros s' c C'. rewrite (calm_explained s' c C'). now apply calm_drop.
Qed.

Lemma calm_barrier_step s g s' : calm s -> barrier_step L s g = Some s' -> calm s'.
Proof.
  intros C E. unfold barrier_step, cut in E. cbv zeta in E.
  repeat match type of E with
         | (match ?x with _ => _ end) = Some _ => destruct x
         | (if ?b then _ else _) = Some _ => destruct b
         | None = Some _ => discriminate E
         end;
    take E;
    first [ now apply calm_open_trial | now apply calm_start_choice, calm_choices | exact C
          | now apply calm_refuse_stuck | (apply calm_fold; [intros; now apply calm_freeze|exact C]) ].
Qed.

Lemma calm_handed_up s g : calm s -> calm (handed_up s g).
Proof.
  intros C. unfold handed_up. destruct (find_group s g) as [h|]; [|exact C]. destruct (for_hole h); [|exact C].
  apply calm_edit; [exact C|]. intros k M. exact M.
Qed.

Lemma calm_own_step s g s' : calm s -> own_step L s g = Some s' -> calm s'.
Proof.
  intros C E. unfold own_step in E. cbv zeta in E.
  repeat match type of E with
         | (match ?x with _ => _ end) = Some _ => destruct x
         | (if ?b then _ else _) = Some _ => destruct b
         | Some (if ?b then _ else _) = Some _ => destruct b
         | None = Some _ => discriminate E
         end;
    take E; try (destruct (value_eqb _ _));
    first [ now apply calm_open_candidate | now apply calm_ended | now apply calm_ended, calm_handed_up
          | now apply calm_back_to | now apply calm_keep
          | now apply calm_again | now apply calm_met_conflict, calm_ended ].
Qed.

Lemma calm_group_decision s g s' : calm s -> group_decision L s g = Some s' -> calm s'.
Proof.
  intros C E. unfold group_decision in E. destruct (_ || _); [discriminate|].
  destruct (own_step L s g) as [s1|] eqn:O; [take E; exact (calm_own_step s g s1 C O)|].
  destruct (ready_barrier L s g); [exact (calm_barrier_step s g s' C E)|discriminate].
Qed.

Lemma calm_refuted n s : calm s -> calm (refuted L n s).
Proof.
  revert s; induction n as [|n IH]; intros s C; [exact C|]. cbn [refuted].
  destruct (least _ _) as [g|]; [|exact C]. destruct (refutation L s g) as [[x v]|]; [|exact C].
  now apply IH, calm_met_conflict.
Qed.

Lemma calm_steps s s' : calm s -> In s' (steps L s) -> calm s'.
Proof.
  intros C H. unfold steps in H. destruct (faulted s); [destruct H|]. destruct (fault_now L s) as [f|].
  - destruct H as [<-|[]]. now apply calm_fault.
  - rewrite (proj1 C) in H. apply in_map_iff in H as (r & <- & Hr). apply calm_refuted. unfold propagation_steps, decision_steps in Hr. apply in_app_or in Hr as [Hr|Hr].
    + apply in_flat_map in Hr as ([i t] & _ & Hr). cbn [fst snd] in Hr. destruct (step_task L s i t) as [s1|] eqn:E; [|destruct Hr].
      destruct Hr as [<-|[]]. exact (calm_step_task s i t s1 C E).
    + apply in_flat_map in Hr as (h & _ & Hr). destruct (group_decision L s (gid h)) as [s1|] eqn:E; cbn in Hr; [|destruct Hr].
      destruct Hr as [<-|[]]. exact (calm_group_decision s (gid h) s1 C E).
Qed.
End KeepsNone.

(* A well-formed running state with no clash covers what it holds. *)
Theorem covered_running (L : language) s j : laws L -> wf L s -> mode_of s = Running -> clash_free L s ->
  In j (items_of s) -> covered L s j.
Proof.
  intros Hl Hw Hm Hc Hj. apply (fixpoint.lemmas.Covering.covered_refl_given_holds L s j Hl Hw Hc); [|exact Hj].
  intros h Hh. exact (proj1 (proj2 (proj1 (calm_iff s Hm) (wf_running_keeps_none L s Hw))) h Hh).
Qed.

(* Every step of a run that is not explaining keeps it keeping no
   conflict. *)
Theorem steps_keep_none (L : language) s s' :
  mode_of s = Running -> running_keeps_none s = true -> In s' (steps L s) -> running_keeps_none s' = true.
Proof.
  intros M K H. apply (calm_iff s M) in K.
  pose proof (calm_steps L s s' K H) as C. exact (proj2 (calm_iff s' (proj1 C)) C).
Qed.

Theorem covered_refl_holds (L : language) : covered_refl L.
Proof. intros s j Hl W M C Hj. exact (covered_running L s j Hl W M C Hj). Qed.
