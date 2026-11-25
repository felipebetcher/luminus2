(* The step of `Ret`: the end of a run: an answer returned to its frame (`back_to`): to the asker, to a group's body, to a required answer, to an equation or an action's run. Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Stdlib Require Import List.
From Proof Require Import Engine fixpoint.lemmas.Bounded fixpoint.Information fixpoint.lemmas.Covering fixpoint.Ends fixpoint.Tell fixpoint.Meeting fixpoint.lemmas.Foundations
  fixpoint.lemmas.Equate fixpoint.lemmas.Reads fixpoint.lemmas.Edits fixpoint.lemmas.Heads.
Import ListNotations.

Section Ret.
Variable L : language.
Definition is_ret (p : prog) : Prop := exists r, p = Ret r.
Definition sound_ret : Prop := local L is_ret.
Definition grows_ret : Prop := grows L is_ret.
Definition closed_ret (s0 : state) : Prop := closed L s0 is_ret.
Definition rises_ret : Prop := rises L is_ret.

(* A return steps wherever its group has not failed, but where its frame is
   a block's or another group's body: neither reads the information. *)
Theorem rises_ret_holds : rises_ret.
Proof.
  intros I J t s' _ [r Hr] _ Hun _ Hs. pose proof (unfailed_here _ _ _ Hun) as HJ.
  assert (Hf : failed_at (with_tasks (state_of J) [t]) (group_of t) = false)
    by (rewrite <- HJ; now apply failed_at_groups).
  revert Hs. unfold step_task. destruct (waits_for_ever t); [intros; discriminate|]. rewrite Hf, Hr.
  destruct (failed_at (with_tasks (state_of I) [t]) (group_of t)); [discriminate|].
  destruct (stack t) as [|[] ?]; try destruct (same_path (group_of t) _); try destruct l;
    intros H; try discriminate; eexists; reflexivity.
Qed.

(* A hole made, the parts of an imitation made, and a read by head each
   write the groups alone: from two states of one groups and mode, two
   states of one groups, adding the same equation tasks. *)
Lemma made_in_alike s1 s2 g x : groups s1 = groups s2 -> alike_meeting s1 s2 (made_in s1 g x) (made_in s2 g x).
Proof. intros H. unfold made_in. now apply edit_group_alike. Qed.

Lemma make_parts_alike s1 s2 g x h n : groups s1 = groups s2 -> mode_of s1 = mode_of s2 ->
  alike_meeting s1 s2 (make_parts s1 g x h n) (make_parts s2 g x h n).
Proof.
  intros G M. unfold make_parts.
  assert (Hk : forall k, kind_at s1 k = kind_at s2 k) by (intros k; unfold kind_at, find_group; now rewrite G).
  rewrite (chain_groups _ _ g G).
  assert (Sc : filter (fun y0 => match kind_at s1 y0 with Trial _ => true | _ => false end) (chain s2 g)
             = filter (fun y0 => match kind_at s2 y0 with Trial _ => true | _ => false end) (chain s2 g))
    by (apply filter_ext'; intros k; now rewrite Hk).
  rewrite Sc, G.
  assert (Mk : forall sc, filter (fun k => existsb (hole_eqb x) (made k) && within s1 (gid k) sc) (groups s2)
                        = filter (fun k => existsb (hole_eqb x) (made k) && within s2 (gid k) sc) (groups s2))
    by (intros sc; apply filter_ext'; intros k; now rewrite (within_groups s1 s2 _ _ G)).
  rewrite Mk.
  apply fold_alike; [|exact M|now apply alike_meeting_refl].
  intros k b1 b2 Gb Mb. apply fold_alike; [|exact Mb|now apply alike_meeting_refl].
  intros p c1 c2 Gc _. now apply made_in_alike.
Qed.

Lemma read_head_alike s1 s2 g from x h n : groups s1 = groups s2 -> mode_of s1 = mode_of s2 ->
  alike_meeting s1 s2 (read_head L s1 g from x h n) (read_head L s2 g from x h n).
Proof.
  intros G M. unfold read_head. rewrite (same_class_groups _ _ _ _ _ G).
  pose proof (edit_group_alike s1 s2 g (fun k => with_heads_read k (x :: heads_read k)) G) as E.
  destruct (same_class s2 g (of_hole L x) (imitation L x h n)); [exact E|].
  eapply alike_meeting_trans; [exact E|].
  destruct (alike_meeting_mode _ _ _ _ E) as [M1 M2].
  assert (ME : mode_of (edit_group s1 g (fun k => with_heads_read k (x :: heads_read k)))
             = mode_of (edit_group s2 g (fun k => with_heads_read k (x :: heads_read k)))) by congruence.
  pose proof (make_parts_alike _ _ g x h n (proj1 E) ME) as P.
  eapply alike_meeting_trans; [exact P|].
  destruct (alike_meeting_mode _ _ _ _ P) as [P1 P2].
  unfold tell. apply equated_alike; [exact (proj1 P)|congruence].
Qed.

(* What an accepted equation's run writes, one kept write at a time. *)
Definition kept_write_step (from : list source) (about : option hole) g (b : block) (deps : list source) (x : state)
  (e : kept_write) : state :=
  match e with
  | KeptTell u w => equated L x g (Teller from about) None false u w
  | KeptMade u => made_in x g u
  | KeptRead u h n => read_head L x g from u h n
  | KeptFact f v => match fact_told L x g from (block_eqb (owner L f) b) f v with Some x' => x' | None => x end
  | KeptPost a => post_in L x g a b deps
  | KeptDecide u v => decide L x g from u v
  end.

Lemma kept_write_step_beside s from about g b deps x y e : beside s x y ->
  beside s (kept_write_step from about g b deps x e) (kept_write_step from about g b deps y e).
Proof.
  intros H. pose proof H as ((G & _ & _ & _ & _ & _ & M) & _). destruct e as [u w|u|u h n|f v|a|u v]; unfold kept_write_step.
  - now apply beside_equated.
  - unfold made_in. now apply beside_edit.
  - unfold read_head. cbv zeta. rewrite (same_class_groups x y _ _ _ G).
    assert (H1 : beside s (edit_group x g (fun k => with_heads_read k (u :: heads_read k)))
                          (edit_group y g (fun k => with_heads_read k (u :: heads_read k)))) by now apply beside_edit.
    destruct (same_class y g (of_hole L u) (imitation L u h n)); [exact H1|].
    unfold tell. apply beside_equated, make_parts_beside, H1.
  - pose proof (fact_told_beside L s x y g from (block_eqb (owner L f) b) f v H) as T.
    destruct (fact_told L x g from _ f v), (fact_told L y g from _ f v); try contradiction; [exact T|exact H].
  - now apply post_in_beside.
  - unfold decide. now apply decided_in_beside.
Qed.

(* A return to its frame reads the groups alone: the group whose body it
   ends, whether a required answer agrees or an action answers, and an
   equation's acceptance,
   whose kept writes each step beside. A block's question returns by the
   block's own step, not by this one. *)
Lemma back_to_beside s A i t r : same_but_tasks s A -> tasks A = [t] ->
  (forall b rest, stack t <> BlockOf b :: rest) -> beside s (back_to L s i t r) (back_to L A 0 t r).
Proof.
  intros HA TA NB. pose proof (proj1 HA) as G.
  pose proof (beside_start s i t A [] HA TA) as R.
  unfold back_to. rewrite (sources_alike L s A t HA). destruct (stack t) as [|fr rest] eqn:St; [exact (beside_start s i t A _ HA TA)|].
  destruct fr as [k op nm|q0 x0 k op nm m|g|q a|a b about kept|a|b]; try exact (beside_start s i t A _ HA TA).
  - destruct (round_end_of L q0 x0 r); exact (beside_start s i t A _ HA TA).
  - replace (find_group A g) with (find_group s g) by (unfold find_group; now rewrite G).
    destruct (find_group s g) as [h|]; [|exact R]. destruct (is_failed h); [exact R|].
    now apply set_group_beside.
  - rewrite (passed_on_groups A s _ _ _ (eq_sym G)). destruct (agrees L q a r); [exact R|now apply beside_conflict].
  - destruct r as [v|d|]; [|destruct about as [x|]; [now apply beside_fault|now apply beside_conflict]..].
    apply (fold_beside s (kept_write_step (sources_of L s t) about (group_of t) (works_for t) (depends t))).
    + intros x y e H. now apply kept_write_step_beside.
    + unfold tell. now apply beside_equated.
  - rewrite (passed_on_groups A s _ _ _ (eq_sym G)). destruct r; [exact R|now apply beside_conflict..].
  - exfalso. exact (NB b rest eq_refl).
Qed.

Lemma ret_beside s i t s' A : (exists r, program t = Ret r) ->
  same_but_tasks s A -> tasks A = [t] -> step_task L s i t = Some s' ->
  exists s'', step_task L A 0 t = Some s'' /\ beside s s' s''.
Proof.
  intros (r & Hp) HA TA Hs.
  unfold step_task in Hs |- *. destruct (waits_for_ever _); [discriminate|]. rewrite (failed_alike s A _ HA).
  destruct (failed_at s (group_of t)); [discriminate|]. rewrite Hp in Hs |- *.
  assert (Go : (forall b rest, stack t <> BlockOf b :: rest) -> Some (back_to L s i t r) = Some s' ->
               exists s'', Some (back_to L A 0 t r) = Some s'' /\ beside s s' s'').
  { intros NB E. apply some_inj in E. subst s'. eexists; split; [reflexivity|]. now apply back_to_beside. }
  destruct (stack t) as [|fr rest] eqn:St; [apply Go; [intros b rest E; discriminate E|exact Hs]|].
  destruct fr; try (apply Go; [intros b' rest' E; injection E as E; discriminate E|exact Hs]).
  - destruct (same_path (group_of t) g); [|discriminate]. apply Go; [intros b' rest' E; injection E as E; discriminate E|exact Hs].
  - discriminate.
Qed.

(* A return steps alike in a state and in the information it holds,
   beside its task alone. *)
Theorem sound_ret_holds : sound_ret.
Proof. apply (local_of_beside L). intros s i t s' A _ _ Hp HA TA Hs. exact (ret_beside s i t s' A Hp HA TA Hs). Qed.

(* ------------------------------------------------------------ a kept write keeps what was held *)

(* [r'] holds the names apart and runs, and where it has not faulted, [r]
   had not: [r'] raises [r]'s entries, keeps its tasks, and covers what
   [r] covers but tasks and the values of facts. *)
Definition kept_rises (r r' : state) : Prop :=
  names_apart r' /\ mode_of r' = Running /\
  (faulted r' = None -> faulted r = None /\ rises_to L r r' /\ incl (tasks r) (tasks r') /\
     forall j, (forall u, j <> ITask u) -> (forall g f w, j <> IFact g f w) -> covered L r j -> covered L r' j).

Section KeptRises.
Hypothesis Hl : laws L.

Lemma kept_rises_trans r1 r2 r3 : kept_rises r1 r2 -> kept_rises r2 r3 -> kept_rises r1 r3.
Proof.
  intros (_ & _ & K1) (D3 & M3 & K3). split; [exact D3|]. split; [exact M3|]. intros F3.
  destruct (K3 F3) as (F2 & R2 & T2 & C2). destruct (K1 F2) as (F1 & R1 & T1 & C1).
  split; [exact F1|]. split; [exact (rises_to_trans L Hl _ _ _ R1 R2)|]. split; [exact (incl_tran T1 T2)|].
  intros j Nt Nf C. apply C2; [exact Nt|exact Nf|]. now apply C1.
Qed.

Lemma kept_rises_refl r : names_apart r -> mode_of r = Running -> kept_rises r r.
Proof.
  intros D M. split; [exact D|]. split; [exact M|]. intros F. split; [exact F|].
  split; [apply rises_to_refl, Hl|]. split; [apply incl_refl|]. auto.
Qed.

Lemma fold_kept_rises {A} (F : state -> A -> state) l r :
  (forall q z, names_apart q -> mode_of q = Running -> kept_rises q (F q z)) ->
  names_apart r -> mode_of r = Running -> kept_rises r (fold_left F l r).
Proof.
  intros HF. revert r. induction l as [|z l IH]; intros r D M; [now apply kept_rises_refl|]. cbn.
  pose proof (HF r z D M) as K. eapply kept_rises_trans; [exact K|].
  apply IH; [exact (proj1 K)|exact (proj1 (proj2 K))].
Qed.

Lemma kept_rises_grown ok r r' : names_apart r -> mode_of r = Running -> grown ok r r' ->
  (forall j, covered L r j -> covered L r' j) -> kept_rises r r'.
Proof.
  intros D M Gr C. pose proof Gr as (G & T & _ & _ & _ & _ & _ & F & Mo).
  split; [exact (names_apart_grown _ _ _ G D)|]. split; [congruence|]. intros F'. split; [congruence|].
  split; [split|split].
  - intros g. apply (failed_at_grown ok r r' G).
  - intros g f w A. right. exists w. rewrite (layer_facts_grown ok r r' G). split; [exact A|apply le_refl, Hl].
  - exact T.
  - intros j _ _. apply C.
Qed.

Lemma kept_rises_way r r' : on_way L r r' -> faulted r' = faulted r -> kept_rises r r'.
Proof.
  intros (D & M & R & T & C) F. split; [exact D|]. split; [exact M|]. intros F'. split; [congruence|].
  split; [exact R|]. split; [rewrite T; apply incl_refl|exact C].
Qed.

Lemma on_way_refl r : names_apart r -> mode_of r = Running -> on_way L r r.
Proof. intros D M. split; [exact D|]. split; [exact M|]. split; [apply rises_to_refl, Hl|]. split; [reflexivity|auto]. Qed.

Lemma kept_rises_equated r g by0 kept br a b : names_apart r -> mode_of r = Running ->
  (br = true -> forall x v, decided_side L (Equality a b [] true) = Some (x, v) -> decision_of L r g x = None) ->
  kept_rises r (equated L r g by0 kept br a b).
Proof.
  intros D M Dec. apply (kept_rises_grown (fun _ => True)); [exact D|exact M|now apply equated_grown|].
  intros j C. unfold equated. apply (meeting_grows_holds L); [exact Hl|exact D|exact Dec|exact C].
Qed.

Lemma kept_rises_edit r g e : names_apart r -> mode_of r = Running -> keeps_layers e -> kept_rises r (edit_group r g e).
Proof.
  intros D M E. pose proof (edit_layers_kept r g e E) as K.
  split; [apply names_apart_edit; [intros h; exact (proj1 (E h))|exact D]|].
  split; [unfold edit_group, set_group; destruct (find_group r g); exact M|].
  intros F. split; [rewrite <- F; symmetry; apply faulted_edit_group|].
  split; [exact (rises_to_layers L Hl _ _ K)|]. split; [rewrite (proj1 (proj2 K)); apply incl_refl|].
  intros j _ _ C. now apply covered_edit.
Qed.

Lemma kept_rises_made_in r g x : names_apart r -> mode_of r = Running -> kept_rises r (made_in r g x).
Proof. intros D M. unfold made_in. apply kept_rises_edit; [exact D|exact M|apply made_in_keeps_layers]. Qed.

Lemma kept_rises_make_parts r g x h n : names_apart r -> mode_of r = Running -> kept_rises r (make_parts r g x h n).
Proof.
  intros D M. unfold make_parts. cbv zeta. apply fold_kept_rises; [|exact D|exact M]. intros q k Dq Mq.
  apply fold_kept_rises; [|exact Dq|exact Mq]. intros q' p Dq' Mq'. now apply kept_rises_made_in.
Qed.

Lemma kept_rises_read_head r g from x h n : names_apart r -> mode_of r = Running -> kept_rises r (read_head L r g from x h n).
Proof.
  intros D M. unfold read_head. cbv zeta.
  pose proof (kept_rises_edit r g (fun k => with_heads_read k (x :: heads_read k)) D M (heads_read_keeps_layers x)) as K1.
  destruct (same_class _ _ _ _); [exact K1|].
  eapply kept_rises_trans; [exact K1|]. destruct K1 as (D1 & M1 & _).
  pose proof (kept_rises_make_parts _ g x h n D1 M1) as K2. eapply kept_rises_trans; [exact K2|].
  destruct K2 as (D2 & M2 & _). unfold tell. apply kept_rises_equated; [exact D2|exact M2|intros E; discriminate E].
Qed.

Lemma kept_rises_fact r g from mine f v : names_apart r -> mode_of r = Running ->
  kept_rises r (match fact_told L r g from mine f v with Some r' => r' | None => r end).
Proof.
  intros D M. pose proof (on_way_refl r D M) as W0.
  unfold fact_told. cbv zeta.
  destruct (takes_tell L r g f).
  - destruct (told_in L r g f (Told v from)) as [r1|] eqn:T.
    + apply kept_rises_way; [exact (on_way_told_in L Hl r r g f _ r1 W0 T)|exact (told_in_faulted L _ _ _ _ _ T)].
    + apply kept_rises_way; [exact (on_way_clashed L Hl r r g f from W0)|apply clashed_faulted].
  - destruct (negb mine); [apply kept_rises_way; [apply (on_way_conflict L Hl); exact W0|apply met_conflict_faulted]|].
    destruct (held L r g f) as [w|]; [|now apply kept_rises_refl].
    destruct (join L f (holds w) v) as [u|]; [|apply kept_rises_way; [apply (on_way_conflict L Hl); exact W0|apply met_conflict_faulted]].
    destruct (value_eqb u (holds w)); now apply kept_rises_refl.
Qed.

Lemma kept_rises_post r g a b deps : names_apart r -> mode_of r = Running -> kept_rises r (post_in L r g a b deps).
Proof.
  intros D M. unfold post_in. cbv zeta. destruct (posted_here r g (Performed a)); [now apply kept_rises_refl|].
  pose proof (Equate.posting_grown (fun _ => False) r g (Performed a) D) as Gr.
  assert (K : kept_rises r (posting r g (Performed a))).
  { apply (kept_rises_grown (fun _ => False)); [exact D|exact M|exact Gr|]. intros j C.
    apply (covered_grown L (fun _ => False) r); [exact D|exact Gr| |exact C].
    intros g' y w Hw. rewrite (decision_of_grown L _ _ _ (proj1 Gr)); [exact Hw|]. intros e []. }
  eapply kept_rises_trans; [exact K|]. destruct K as (D1 & M1 & _). set (r1 := posting r g (Performed a)) in *.
  destruct (Nat.eqb (stage L a) 0); (split; [exact D1|]); (split; [exact M1|]); intros F.
  - split; [exact F|]. split; [apply (rises_to_groups L Hl); reflexivity|]. split; [intros u Hu; right; exact Hu|].
    intros j Nt _ C. now apply covered_with_tasks.
  - split; [exact F|]. split; [apply (rises_to_groups L Hl); reflexivity|]. split; [apply incl_refl|].
    intros j _ _ C. now apply covered_with_choices.
Qed.

Lemma kept_rises_two_decisions r g x : names_apart r -> mode_of r = Running -> kept_rises r (two_decisions L r g x).
Proof.
  intros D M. unfold two_decisions.
  apply kept_rises_way; [apply (on_way_conflict L Hl); now apply on_way_refl|apply met_conflict_faulted].
Qed.

Lemma kept_rises_decide r g from x v : names_apart r -> mode_of r = Running -> kept_rises r (decide L r g from x v).
Proof.
  intros D M. unfold decide, decided_in. cbv zeta. rewrite M.
  destruct (marked_as r g is_unequal _); [now apply kept_rises_refl|].
  destruct (decision_of L r g (decided_hole x)) as [w|] eqn:N.
  - destruct (value_eqb w v); [now apply kept_rises_refl|now apply kept_rises_two_decisions].
  - set (r1 := fold_left _ _ r).
    assert (K1 : kept_rises r r1) by (apply fold_kept_rises; [intros q z Dq Mq; now apply kept_rises_two_decisions|exact D|exact M]).
    assert (N1 : decision_of L r1 g (decided_hole x) = None).
    { unfold r1. rewrite <- N. apply (fold_invariant (fun q => decision_of L q _ _ = decision_of L r _ _)); [|reflexivity].
      intros q z E. now rewrite two_decisions_decision. }
    eapply kept_rises_trans; [exact K1|]. destruct K1 as (D1 & M1 & _).
    apply kept_rises_equated; [exact D1|exact M1|]. intros _ y w D'. unfold decided_side in D'. cbn [one other] in D'.
    rewrite (proj1 (proj1 Hl)) in D'. injection D' as <- _. exact N1.
Qed.

(* Each write an accepted equation's run kept keeps what was held. *)
Lemma kept_rises_step from about g b deps r e : names_apart r -> mode_of r = Running ->
  kept_rises r (kept_write_step from about g b deps r e).
Proof.
  intros D M. destruct e; unfold kept_write_step;
    [apply kept_rises_equated; [exact D|exact M|intros E; discriminate E]
    |now apply kept_rises_made_in|now apply kept_rises_read_head|now apply kept_rises_fact
    |now apply kept_rises_post|now apply kept_rises_decide].
Qed.
End KeptRises.

(* A task returns to a group's body only where the group has no outcome
   yet, or has failed, as `well_formed` holds (`bodies_unanswered`). *)
Definition body_unanswered (s : state) (t : task) : Prop :=
  forall g rest h, stack t = MainOf g :: rest -> find_group s g = Some h -> main h = None \/ is_failed h = true.

Lemma wf_body_unanswered s t : wf L s -> In t (tasks s) -> body_unanswered s t.
Proof.
  intros W Ht g rest h St F. pose proof (wf_bodies_unanswered L s W) as B. unfold bodies_unanswered in B.
  rewrite forallb_forall in B. specialize (B t Ht). rewrite St, F in B. unfold is_failed.
  destruct (main h) as [[]|]; [discriminate B|now right|now left].
Qed.

(* A step that only grows the groups, and adds no equation, keeps what is
   covered and the names apart. *)
Lemma grown_covers x r j : names_apart x -> grown (fun _ => False) x r -> covered L x j -> names_apart r /\ covered L r j.
Proof.
  intros D G C. split; [exact (names_apart_grown _ _ _ (proj1 G) D)|].
  apply (covered_grown L (fun _ => False) x); [exact D|exact G| |exact C].
  intros g y w Hw. rewrite (decision_of_grown L _ _ _ (proj1 G)); [exact Hw|]. intros e [].
Qed.

(* A return keeps what the state held, but its task: a group's body
   answers where the group had no outcome; a required answer that
   disagrees, an action refused and an equation refused meet a conflict; an equation
   accepted tells, then writes what its run kept, each of which keeps what
   was held where no fault ends the run (`kept_rises_step`). *)
Theorem grows_ret_holds : grows_ret.
Proof.
  generalize (ends_grow_holds L) (wf_clash_free_holds L).
  intros Hends Hcf s i t s' Hl Hm Hwf Ht (r & Hp) Hs Hf j Hj Hne.
  pose proof (wf_body_unanswered s t Hwf (nth_error_In _ _ Ht)) as Once.
  pose proof (wf_names_apart L s Hwf) as D.
  assert (Rep : forall ts, covered L (replace s i ts) j) by (intros ts; now apply (covered_replace L s i t)).
  assert (D0 : names_apart (replace s i [])) by exact D.
  assert (M0 : mode_of (replace s i []) = Running) by exact Hm.
  (* the end of a step from a state whose names are apart and covers [j] *)
  assert (End : forall x, names_apart x -> covered L x j -> s' = x -> covered L (step_ends L s') j).
  { intros x Dx Cx ->. now apply Hends. }
  unfold step_task in Hs. destruct (waits_for_ever _); [discriminate|]. destruct (failed_at s (group_of t)); [discriminate|]. rewrite Hp in Hs.
  assert (Back : (forall b rest, stack t <> BlockOf b :: rest) -> Some (back_to L s i t r) = Some s' ->
                 covered L (step_ends L s') j).
  { intros NB E. assert (E' : s' = back_to L s i t r) by congruence. clear E.
    unfold back_to in E'. destruct (stack t) as [|fr rest] eqn:St; [exact (End (replace s i _) D (Rep _) E')|].
    destruct fr as [k op nm|q0 x0 k op nm m|g|q a|a b about kept|a|b].
    - exact (End (replace s i _) D (Rep _) E').
    - destruct (round_end_of L q0 x0 r); exact (End (replace s i _) D (Rep _) E').
    - destruct (find_group s g) as [h|] eqn:F; [|exact (End (replace s i _) D (Rep _) E')].
      destruct (is_failed h) eqn:Fh; [exact (End (replace s i _) D (Rep _) E')|].
      destruct (Once g rest h St F) as [Mh|Fh']; [|congruence].
      destruct (grown_covers _ _ j D0 (with_main_grown _ (replace s i []) g h r (name t) D0 F Mh) (Rep _)) as [Dr Cr].
      exact (End _ Dr Cr E').
    - destruct (agrees L q a r); [exact (End (replace s i _) D (Rep _) E')|].
      destruct (grown_covers _ _ j D0 (met_conflict_grown _ _ (group_of t) (Conflict (Unmet q a) (passed_on s (group_of t) (sources_of L s t) r)) None M0 D0) (Rep _))
        as [Dr Cr].
      exact (End _ Dr Cr E').
    - assert (Refused_ : (forall v, r <> Ok v) -> covered L (step_ends L s') j).
      { intros Nr. destruct r as [v|d|]; [now destruct (Nr v)| |];
          (destruct about as [x|]; [subst s'; now rewrite faulted_ends in Hf|]);
          (destruct (grown_covers _ _ j D0 (met_conflict_grown _ _ (group_of t) (Conflict Unequal (sources_of L s t)) (Some (OfValue a)) M0 D0) (Rep _))
             as [Dr Cr]; exact (End _ Dr Cr E')). }
      destruct r as [v|d|]; [|apply Refused_; intros v E; discriminate E..].
      (* the tell, then each kept write *)
      assert (K : kept_rises (replace s i []) s').
      { rewrite E'. cbv zeta.
        assert (K1 : kept_rises (replace s i []) (tell L (replace s i []) (group_of t) (sources_of L s t) a b))
          by (unfold tell; apply kept_rises_equated; [exact Hl|exact D0|exact M0|intros E; discriminate E]).
        eapply kept_rises_trans; [exact Hl|exact K1|]. destruct K1 as (D1 & M1 & _).
        exact (fold_kept_rises Hl (kept_write_step (sources_of L s t) about (group_of t) (works_for t) (depends t)) kept _
                 (fun q e Dq Mq => kept_rises_step Hl _ _ _ _ _ q e Dq Mq) D1 M1). }
      assert (Fs : faulted s' = None).
      { rewrite <- Hf. symmetry.
        exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (ends_read_groups_holds L s' s' eq_refl eq_refl eq_refl)))))))). }
      destruct K as (Ds & _ & K). destruct (K Fs) as (_ & R & T & C).
      apply Hends; [exact Hl|exact Ds|].
      destruct j; try (apply C; [intros ? E; discriminate E|intros ? ? ? E; discriminate E|exact (Rep [])]).
      + right. apply holds_task_in, T. cbn. apply (in_without _ i t); [exact Ht|exact (task_item_back _ _ Hj)|].
        intros ->. now apply Hne.
      + destruct (fact_item s g f v0 Hj) as (h & Hh & <- & Hfv).
        assert (A : assoc fact_eqb (layer_facts s (gid h)) f = Some v0).
        { unfold layer_facts. rewrite (find_group_named s h (wf_groups_apart L s Hwf) Hh). apply assoc_apart; [|exact Hfv].
          pose proof (wf_facts_apart L s Hwf) as Fa. unfold facts_apart in Fa. rewrite forallb_forall in Fa. exact (Fa h Hh). }
        rewrite <- (layer_facts_groups (replace s i []) s (gid h) eq_refl) in A.
        destruct (proj2 R _ _ _ A) as [Fg|(w' & A' & Le)]; [left; exists (gid h); now split|].
        right. destruct (held_above_first L s' (gid h) f w' Hl A') as (w & Hw & J).
        exists w. split; [exact Hw|]. exact (le_trans L Hl _ _ _ _ Le J).
    - destruct r as [v|d|]; [exact (End (replace s i _) D (Rep _) E')|..];
        (match type of E' with _ = met_conflict _ ?g ?c ?o =>
           destruct (grown_covers _ _ j D0 (met_conflict_grown _ _ g c o M0 D0) (Rep _)) as [Dr Cr]; exact (End _ Dr Cr E') end).
    - exfalso. exact (NB b rest eq_refl). }
  destruct (stack t) as [|fr rest] eqn:St; [apply Back; [intros b rest E; discriminate E|exact Hs]|].
  destruct fr; try (apply Back; [intros b' rest' E; injection E as E; discriminate E|exact Hs]).
  - destruct (same_path (group_of t) g); [|discriminate]. apply Back; [intros b' rest' E; injection E as E; discriminate E|exact Hs].
  - discriminate.
Qed.

End Ret.
