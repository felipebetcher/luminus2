(* Layer 4, the explanation: the statements NECESSARY.md adds to those of
   EngineStatements.v. The search (search/holes.sh) runs every program
   explaining beside running and checks them on every end.

   - `explains_every_refusal` and `explains_only_refusals`: each block the
     run refuses has an error of its own, a root of the explanation of its
     work (`explanation_of`), and a block that answers has none. The second
     holds where a block that opens its try answers what the try comes to
     (`blocks_give_their_try`).
   - `sources_commute`: two steps of tasks, explaining, taken in either
     order, keep alike what each fact, equality and task comes from.

   The first two are proved below from three lemmas over whole runs, each
   checked by the search: `explaining_keeps_a_root`, of the explaining run
   alone, on every explaining state; `refused_where_the_run_is` and
   `answers_where_the_run_does`, which relate it to a run in any order and
   rest on layer 2's `every_order_ends_alike`, on every end. What is
   proved here is that a conflict a block kept that rests on no other is
   a root of the block's explanation: reading it through the store and
   merging it with the others of its class or fact makes it rest on
   none. *)
From Stdlib Require Import List.
From Proof Require Import Engine EngineStatements General.
Import ListNotations.

Section Explanation.
Variable L : language.

(* The roots of the explanation of the block [b]: its error is the least
   of them. *)
Definition roots_of (s : state) (b : block) : list conflict := filter is_root (explanation_of L s b).

Definition explains_every_refusal : Prop :=
  forall bs given s e, laws L ->
    runs L (start L Running bs given) s -> at_end L s -> faulted s = None ->
    runs L (start L Explaining bs given) e -> at_end L e -> faulted e = None ->
    forall b, verdict_of s b = Some TakenBack -> roots_of e b <> [].

(* A block whose question opens its try as its first step answers what
   the try comes to. *)
Definition blocks_give_their_try : Prop :=
  forall b body k, rule L (block_question L b) = Attempt body k -> forall r, k r = Ret r.

Definition explains_only_refusals : Prop :=
  forall bs given s e, laws L -> blocks_give_their_try ->
    runs L (start L Running bs given) s -> at_end L s -> faulted s = None ->
    runs L (start L Explaining bs given) e -> at_end L e -> faulted e = None ->
    forall b v, verdict_of s b = Some (Ok v) -> roots_of e b = [].

Definition sources_commute : Prop :=
  forall s i j t u s1 s2 i' j' s12 s21, laws L -> reached L s -> mode_of s = Explaining -> fault_free L s -> i <> j ->
    nth_error (tasks s) i = Some t -> nth_error (tasks s) j = Some u ->
    step_task L s i t = Some s1 -> step_task L s j u = Some s2 ->
    nth_error (tasks (step_ends L s1)) j' = Some u -> step_task L (step_ends L s1) j' u = Some s12 ->
    nth_error (tasks (step_ends L s2)) i' = Some t -> step_task L (step_ends L s2) i' t = Some s21 ->
    alike L (step_ends L s12) (step_ends L s21).


(* What the explanation keeps of the block [b], before it is read through
   the store: the conflicts its work discarded, and the entries of its
   groups, as `explanation_of` finds them. *)
Definition kept_of (s : state) (b : block) : list conflict :=
  filter (in_work b) (conflicts s) ++
  flat_map (fun h => if block_eqb (block_around s (gid h)) b
                     then match find_group s (gid h) with Some k => map fst (met_here k) | None => [] end
                     else []) (groups s).
(* One of them rests on no other conflict. *)
Definition rooted_in (s : state) (b : block) : Prop := exists c, In c (kept_of s b) /\ rests (from_of c) = false.

(* The explaining run keeps, of a block, a conflict that rests on no
   other from the first it meets on, and then it is not answered; or it
   keeps none, and it is not refused by the engine. *)
Definition explaining_keeps_a_root : Prop :=
  forall bs given e b, laws L -> runs L (start L Explaining bs given) e ->
    (rooted_in e b /\ (verdict_of e b = None \/ verdict_of e b = Some TakenBack)) \/
    (kept_of e b = [] /\ verdict_of e b <> Some TakenBack).

(* A block the run refuses, the explanation refuses: what fails it
   running, the explanation keeps, and a group that kept a conflict ends
   refused. *)
Definition refused_where_the_run_is : Prop :=
  forall bs given s e, laws L ->
    runs L (start L Running bs given) s -> at_end L s -> faulted s = None ->
    runs L (start L Explaining bs given) e -> at_end L e -> faulted e = None ->
    forall b, verdict_of s b = Some TakenBack -> verdict_of e b = Some TakenBack.

(* A block the run answers, the explanation answers. *)
Definition answers_where_the_run_does : Prop :=
  forall bs given s e, laws L -> blocks_give_their_try ->
    runs L (start L Running bs given) s -> at_end L s -> faulted s = None ->
    runs L (start L Explaining bs given) e -> at_end L e -> faulted e = None ->
    forall b v, verdict_of s b = Some (Ok v) -> exists w, verdict_of e b = Some (Ok w).

Lemma rests_app l1 l2 : rests (l1 ++ l2) = rests l1 || rests l2.
Proof. apply existsb_app. Qed.

Lemma rests_after_none l : rests (after_none l) = false.
Proof. induction l as [|[] l IH]; cbn; auto. Qed.

Lemma rests_places_in l : rests (places_in l) = false.
Proof. induction l as [|[] l IH]; cbn; auto. Qed.

Lemma rests_read_none l : rests (read_none l) = rests l.
Proof. induction l as [|[] l IH]; cbn; auto. Qed.

(* Reading through the store adds places alone. *)
Lemma read_through_rests n s g seen todo acc : rests (read_through L n s g seen todo acc) = rests acc.
Proof.
  revert seen todo acc; induction n as [|n IH]; intros seen todo acc; [reflexivity|].
  destruct todo as [|x rest]; [reflexivity|]. cbn.
  destruct (existsb _ seen); rewrite IH; [reflexivity|].
  now rewrite rests_app, rests_places_in.
Qed.

Lemma read_sources_rests s g mine from : rests (read_sources L s g mine from) = rests from.
Proof. unfold read_sources. now rewrite read_through_rests, rests_read_none. Qed.

(* One step of merging the entries of one conflict. *)
Definition merge_step (one_with : conflict * option subject -> conflict * option subject -> bool)
    (acc : list (conflict * option subject)) (e : conflict * option subject) : list (conflict * option subject) :=
  if existsb (one_with e) acc
  then map (fun a => if one_with e a
                     then let both := from_of (fst a) ++ from_of (fst e) in
                          (Conflict (what_of (fst a)) (if rests (from_of (fst a)) && rests (from_of (fst e)) then both else after_none both), snd a)
                     else a) acc
  else acc ++ [e].

Lemma merged_entries_merge s h :
  merged_entries s h =
  fold_left (merge_step (fun e a => same_kind (what_of (fst a)) (what_of (fst e)) &&
                                    match snd a, snd e with Some y, Some x => same_subject s h x y | _, _ => false end))
            (match find_group s h with Some k => met_here k | None => [] end) [].
Proof. reflexivity. Qed.

Definition unrested (a : conflict * option subject) : Prop := rests (from_of (fst a)) = false.

(* An entry that rests on no other conflict merged with others: the
   conflict they make rests on none. *)
Lemma merge_step_keeps one_with acc e :
  (exists a, In a acc /\ unrested a) \/ unrested e -> exists a, In a (merge_step one_with acc e) /\ unrested a.
Proof.
  unfold merge_step, unrested. destruct (existsb (one_with e) acc) eqn:X.
  - assert (Merged : forall a, In a acc -> (one_with e a = true -> rests (from_of (fst e)) = false) ->
                     rests (from_of (fst a)) = false \/ one_with e a = true ->
                     exists a', In a' (map (fun a => if one_with e a
                                                     then let both := from_of (fst a) ++ from_of (fst e) in
                                                          (Conflict (what_of (fst a)) (if rests (from_of (fst a)) && rests (from_of (fst e)) then both else after_none both), snd a)
                                                     else a) acc) /\ rests (from_of (fst a')) = false).
    { intros a Ha Fe Fa. eexists; split; [apply in_map, Ha|]. cbv beta zeta.
      destruct (one_with e a) eqn:W; [|destruct Fa as [Fa|Fa]; [exact Fa|discriminate]].
      cbn. destruct (rests (from_of (fst a))) eqn:Ra; cbn.
      - rewrite (Fe eq_refl). apply rests_after_none.
      - apply rests_after_none. }
    intros [(a & Ha & Ua)|Ue].
    + destruct (one_with e a) eqn:W.
      * eexists; split; [apply in_map, Ha|]. cbv beta zeta. rewrite W. cbn. rewrite Ua. apply rests_after_none.
      * eexists; split; [apply in_map, Ha|]. cbv beta zeta. now rewrite W.
    + apply existsb_exists in X as (a & Ha & W). apply (Merged a Ha (fun _ => Ue) (or_intror W)).
  - intros [(a & Ha & Ua)|Ue]; [exists a|exists e]; split; auto; apply in_or_app; [now left|right; now left].
Qed.

Lemma merge_keeps one_with l acc :
  (exists a, In a acc /\ unrested a) \/ (exists e, In e l /\ unrested e) ->
  exists a, In a (fold_left (merge_step one_with) l acc) /\ unrested a.
Proof.
  revert acc; induction l as [|e l IH]; intros acc H; cbn.
  - destruct H as [H|(e & [] & _)]; exact H.
  - apply IH. destruct H as [H|(e' & [<-|He'] & Ue')].
    + left. apply merge_step_keeps. now left.
    + left. apply merge_step_keeps. now right.
    + right. now exists e'.
Qed.


(* A conflict a block kept that rests on no other is a root of its
   explanation. *)
Lemma roots_of_rooted s b : rooted_in s b -> roots_of s b <> [].
Proof.
  intros (c & Hc & Uc).
  assert (Found : exists d, In d (explanation_of L s b) /\ is_root d = true).
  { unfold kept_of in Hc. apply in_app_or in Hc as [Hc|Hc].
    - exists c. split; [apply in_or_app; now left|]. unfold is_root. change (rests_on_a_conflict (from_of c)) with (rests (from_of c)). now rewrite Uc.
    - apply in_flat_map in Hc as (h & Hh & Hc).
      destruct (block_eqb (block_around s (gid h)) b) eqn:Bh; [|destruct Hc].
      destruct (find_group s (gid h)) as [k|] eqn:F; [|destruct Hc].
      apply in_map_iff in Hc as ([c' on] & <- & Hin).
      destruct (merge_keeps (fun e a => same_kind (what_of (fst a)) (what_of (fst e)) &&
                                        match snd a, snd e with Some y, Some x => same_subject s (gid h) x y | _, _ => false end)
                            (met_here k) [] (or_intror (ex_intro _ (c', on) (conj Hin Uc)))) as (a & Ha & Ua).
      exists (Conflict (what_of (fst a)) (read_sources L s (gid h) (snd a) (from_of (fst a)))). split.
      + apply in_or_app; right. apply in_flat_map. exists h; split; [exact Hh|]. rewrite Bh.
        unfold resolved_here. apply in_map_iff. exists a; split; [reflexivity|].
        rewrite merged_entries_merge, F. exact Ha.
      + unfold is_root. change (negb (rests (read_sources L s (gid h) (snd a) (from_of (fst a)))) = true).
        now rewrite read_sources_rests, Ua. }
  destruct Found as (d & Hd & Rd). intros E. unfold roots_of in E.
  assert (In d (filter is_root (explanation_of L s b))) by (apply filter_In; now split).
  rewrite E in H. destruct H.
Qed.

Lemma flat_map_nil_in {A B} (f : A -> list B) l x : flat_map f l = [] -> In x l -> f x = [].
Proof.
  intros E Hx. destruct (f x) as [|y ys] eqn:F; [reflexivity|].
  assert (In y (flat_map f l)) by (apply in_flat_map; exists x; split; [exact Hx|rewrite F; now left]).
  rewrite E in H. destruct H.
Qed.

(* Where a block kept nothing, its explanation is empty. *)
Lemma explanation_of_nothing_kept s b : kept_of s b = [] -> explanation_of L s b = [].
Proof.
  unfold kept_of, explanation_of. intros K. apply app_eq_nil in K. destruct K as [C K]. rewrite C. cbn.
  apply flat_map_nil_on. intros h Hh. pose proof (flat_map_nil_in _ _ h K Hh) as E. cbv beta in E.
  destruct (block_eqb (block_around s (gid h)) b); [|reflexivity].
  unfold resolved_here. rewrite merged_entries_merge.
  destruct (find_group s (gid h)) as [k|]; [|reflexivity].
  destruct (met_here k); [reflexivity|cbn in E; discriminate].
Qed.

Theorem explains_every_refusal_holds :
  explaining_keeps_a_root -> refused_where_the_run_is -> explains_every_refusal.
Proof.
  intros K R bs given s e La Rs Es Fs Re Ee Fe b Vb.
  pose proof (R bs given s e La Rs Es Fs Re Ee Fe b Vb) as Ve.
  destruct (K bs given e b La Re) as [[Ro _]|[_ T]]; [now apply roots_of_rooted|].
  exfalso. exact (T Ve).
Qed.

Theorem explains_only_refusals_holds :
  explaining_keeps_a_root -> answers_where_the_run_does -> explains_only_refusals.
Proof.
  intros K A bs given s e La G Rs Es Fs Re Ee Fe b v Vb.
  destruct (A bs given s e La G Rs Es Fs Re Ee Fe b v Vb) as [w Vw].
  destruct (K bs given e b La Re) as [[_ [N|T]]|[N _]].
  - rewrite Vw in N. discriminate.
  - rewrite Vw in T. discriminate.
  - unfold roots_of. now rewrite (explanation_of_nothing_kept e b N).
Qed.

End Explanation.
