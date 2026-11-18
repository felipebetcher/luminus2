(* A kept answer taken again with fresh holes is what running again
   gives.

   A rule holds a cell only by identity (Design.v, above `path_code`), so
   renaming the cells of a run renames its answer and its store and
   changes nothing else. This file proves it as a simulation: a run from
   a state `s` is matched, step for step, by a run of the renamed program
   from the renamed state `rstate s`, which ends in the renamed state and
   gives the renamed answer (`renamed_runs_alike`, `asked_again`).

   What a renaming is, as parameters of the theorem:
   - `r` renames cell names, injectively; `moved` renames places,
     injectively, and commutes with the two ways a place grows (a step
     on, `advance`, and a rule begun under it, `0 :: _`). A hole made at
     a place is renamed to the hole made at the moved place (`r_cell`), so
     `r` and `moved` are one renaming of what made each hole. For one
     asker that asks at step `h` and again at step `h + d`, `moved` adds
     `d` to the step at the asker's depth of every place in the block
     paths below it, and `r` renames the holes made there alike.
   - `rename r` is its action on values: `cells_of (rename r v)` is
     `map r (cells_of v)`, and `rename r` is injective.
   - A fact `Made n` is renamed to `Made (r n)`; an `Owned` fact is not
     renamed. Whether a fact is made inside the frame (`made_inside`),
     and whether it was made since a place (`made_since`), read the same
     of the renamed fact at the moved place.
   - The joins, the final answers and the declarations commute with the
     renaming; what a question assumes mentions no cell it moves.
   - The rules hold cells only by identity: `renamed (rule q) (rule q)`,
     where `renamed p p'` says `p'` is `p` with its cells renamed, the
     continuation of an ask taking the renamed answer (`answer`).

   The programs covered are those `renamed` relates: asks of every
   reading, of `NewCell Hole` and of questions a rule answers, tells and
   checks. A name is made from the step it is made at (`here`), which
   `moved` changes at the asker's depth, so `NewCell Name` is outside
   this theorem. A question a rule answers and a check are not renamed: its key
   is the asker's view, which mentions no moved cell (`fixed`), and a
   question whose form names a moved cell is outside this theorem. `Put`
   and `Attempt` are outside it too: a value bound in the scope would
   enter the keys of the questions below it, and a frame moves the mark.
   The renamed state keeps the scope, the contexts and the keys open as
   they are; the values of the scope and contexts mention no moved cell.

   Outcomes are related, not equal: an answer by its renaming, a wait by
   the renamed fact, a conflict by the renamed value and the moved place
   (its subject renamed where it is a fact, `rstop`). *)
From Stdlib Require Import List Arith Bool Lia.
From Proof Require Import Design DCore.
Import ListNotations.

Lemma same_path_eq a b : same_path a b = true <-> a = b.
Proof.
  revert b; induction a as [|x a IH]; intros [|y b]; simpl; split; intros H; try discriminate; auto.
  - apply andb_prop in H as [E H]. apply Nat.eqb_eq in E. apply IH in H. subst. auto.
  - inversion H; subst. rewrite Nat.eqb_refl. simpl. apply IH. auto.
Qed.

Section Fresh.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Local Abbreviation run := (run improve final cells_of rule declare).
Local Abbreviation asked := (asked improve final cells_of rule declare).
Local Abbreviation rounds := (rounds improve final cells_of rule declare).
Local Abbreviation checked := (checked improve final cells_of rule declare).
Local Abbreviation wake := (wake improve final cells_of rule declare).

(* The action of a renaming of cell names on values. *)
Variable rename : (nat -> nat) -> nat -> nat.
Variable r : nat -> nat.
Variable moved : list nat -> list nat.

Hypothesis r_injective : forall a b, r a = r b -> a = b.
Hypothesis rename_injective : forall a b, rename r a = rename r b -> a = b.
Hypothesis rename_cells : forall v, cells_of (rename r v) = map r (cells_of v).
Hypothesis r_is_hole : forall n, is_hole (r n) = is_hole n.
Hypothesis moved_injective : forall a b, moved a = moved b -> a = b.
Hypothesis moved_begin : forall x, moved (0 :: x) = 0 :: moved x.
Hypothesis moved_advance : forall x, moved (advance x) = advance (moved x).

(* ------------------------------------------------- the renaming *)

Definition rcode (k : nat) : nat := if Nat.odd k then S (2 * r (Nat.div2 k)) else k.
Definition rfact (f : fact) : fact := match f with Owned b n => Owned b n | Made n => Made (r n) end.
Definition rresult (x : result) : result := match x with Ok v => Ok (rename r v) | Refused d => Refused d end.
(* An optional value as the readings give it (`code`). *)
Definition rcoded (x : nat) : nat := match x with 0 => 0 | S v => S (rename r v) end.
Definition rquestion (q : question) : question :=
  match q with AtLeast f v => AtLeast (rfact f) (rename r v) | Final f => Final (rfact f) | _ => q end.
(* The renamed answer of each question: a count is no value, a cell is
   renamed as a cell, an optional value as one. *)
Definition answer (q : question) (x : result) : result :=
  match x with
  | Refused d => Refused d
  | Ok v =>
      match q with
      | AtLeast _ _ | Depth => Ok v
      | ValueAt _ | KnownAt _ | InForce _ => Ok (rcoded v)
      | NewCell _ => Ok (r v)
      | Final _ | Ruled _ _ | TypeAt _ => Ok (rename r v)
      end
  end.

Definition rentry (e : nat * nat) : nat * nat := (rcode (fst e), rename r (snd e)).
Definition ropen (e : nat * option nat) : nat * option nat := (fst e, option_map (rename r) (snd e)).
Definition rpending (c : pending) : pending :=
  Pending (of_question c) (rename r (told_answer c)) (option_map rcode (on c)) (at_scope c) (at_forces c)
          (map ropen (at_open c)) (of_uses c) (moved (at_place c)).
Definition rstate (s : state) : state :=
  State (map rentry (facts s)) (moved (place s)) (scope s) (forces s) (map ropen (open s))
        (map rpending (waiting s)) (moved (mark s)).

(* What the renaming leaves as it is: the scope, the contexts, and those
   a kept check runs again in. *)
Definition fixed_binding (b : binding) : Prop :=
  rename r (type_ b) = type_ b /\ option_map (rename r) (value b) = value b /\ option_map (rename r) (known b) = known b.
Definition fixed_forces (l : list (nat * option nat)) : Prop := Forall (fun e => option_map (rename r) (snd e) = snd e) l.
Definition fixed_pending (c : pending) : Prop := Forall fixed_binding (at_scope c) /\ fixed_forces (at_forces c).
Definition fixed (s : state) : Prop := Forall fixed_binding (scope s) /\ fixed_forces (forces s) /\ Forall fixed_pending (waiting s).

Inductive renamed : prog -> prog -> Prop :=
  | renamed_ret x : renamed (Ret x) (Ret (rresult x))
  | renamed_ask q k k' : q <> NewCell Name -> (forall x, renamed (k x) (k' (answer q x))) -> renamed (Ask q k) (Ask (rquestion q) k')
  | renamed_tell f v k k' : renamed k k' -> renamed (Tell f v k) (Tell (rfact f) (rename r v) k')
  | renamed_check q us a k k' : renamed k k' -> renamed (Check q us a k) (Check q us (rename r a) k').

Inductive rstop : stop -> stop -> Prop :=
  | rstop_waits f : rstop (Waits f) (Waits (rcode f))
  | rstop_bounded : rstop Bounded Bounded
  | rstop_told a b p : rstop (Conflict a b p) (Conflict (rcode a) (rename r b) (moved p))
  | rstop_checked a b p : rstop (Conflict a b p) (Conflict a (rename r b) (moved p)).

Definition rout (f : result -> result) (o o' : outcome) : Prop :=
  match o with Gives x => o' = Gives (f x) | Stops t => exists t', o' = Stops t' /\ rstop t t' end.

(* The renaming is one of what made each cell, and of what a frame and a
   check read of it. *)
Hypothesis r_cell : forall keys x, r (cell_name Hole keys x) = cell_name Hole keys (moved x).
Hypothesis r_inside : forall o m f,
  made_inside (State [] [] [] [] o [] (moved m)) (rfact f) = made_inside (State [] [] [] [] o [] m) f.
Hypothesis r_since : forall x f, made_since (moved x) (rcode f) = made_since x f.
(* The joins, final answers and declarations commute with it. *)
Hypothesis improve_renamed : forall f a b,
  improve (rcode f) (rename r a) (rename r b) = option_map (rename r) (improve f a b).
Hypothesis final_renamed : forall f a, final (rcode f) (rename r a) = final f a.
Hypothesis join_renamed : forall q a b,
  join_of (declare q) (rename r a) (rename r b) = option_map (rename r) (join_of (declare q) a b).
Hypothesis passes_renamed : forall q a, passes (declare q) (rename r a) = passes (declare q) a.
Hypothesis assumed_fixed : forall q x, assumed (declare q) = Some x -> rename r x = x.
(* The rules hold cells only by identity. *)
Hypothesis rules_renamed : forall q, renamed (rule q) (rule q).

(* ------------------------------------------------- what commutes *)

Lemma odd_succ_double n : Nat.odd (S (2 * n)) = true.
Proof. rewrite Nat.odd_succ, Nat.even_mul. auto. Qed.

Lemma rcode_fact f : rcode (fact_code f) = fact_code (rfact f).
Proof.
  unfold rcode. destruct f as [b n|n]; cbn [fact_code rfact].
  - rewrite Nat.odd_even. auto.
  - replace (Nat.odd (S (2 * n))) with true by (rewrite Nat.odd_succ, Nat.even_mul; auto).
    rewrite Nat.div2_succ_double. auto.
Qed.

Lemma rcode_injective a b : rcode a = rcode b -> a = b.
Proof.
  unfold rcode. pose proof (Nat.div2_odd a) as Ea. pose proof (Nat.div2_odd b) as Eb.
  destruct (Nat.odd a) eqn:Oa, (Nat.odd b) eqn:Ob; cbv iota beta in *; intros E.
  - injection E as E. assert (r (Nat.div2 a) = r (Nat.div2 b)) as E' by lia. apply r_injective in E'. lia.
  - exfalso. rewrite <- E, odd_succ_double in Ob. discriminate.
  - exfalso. rewrite E, odd_succ_double in Oa. discriminate.
  - auto.
Qed.

Lemma eqb_rcode a b : Nat.eqb (rcode a) (rcode b) = Nat.eqb a b.
Proof.
  destruct (Nat.eqb a b) eqn:E.
  - apply Nat.eqb_eq in E. subst. apply Nat.eqb_refl.
  - apply Nat.eqb_neq. intros H. apply rcode_injective in H. apply Nat.eqb_neq in E. auto.
Qed.

Lemma eqb_rename a b : Nat.eqb (rename r a) (rename r b) = Nat.eqb a b.
Proof.
  destruct (Nat.eqb a b) eqn:E.
  - apply Nat.eqb_eq in E. subst. apply Nat.eqb_refl.
  - apply Nat.eqb_neq. intros H. apply rename_injective in H. apply Nat.eqb_neq in E. auto.
Qed.

Lemma eqb_code_option a b : Nat.eqb (code (option_map (rename r) a)) (code (option_map (rename r) b)) = Nat.eqb (code a) (code b).
Proof. destruct a, b; simpl; auto. apply eqb_rename. Qed.

Lemma eqb_code_rcode a b : Nat.eqb (code (option_map rcode a)) (code (option_map rcode b)) = Nat.eqb (code a) (code b).
Proof. destruct a, b; simpl; auto. apply eqb_rcode. Qed.

Lemma same_path_moved a b : same_path (moved a) (moved b) = same_path a b.
Proof.
  destruct (same_path a b) eqn:E.
  - apply same_path_eq in E. subst. apply same_path_eq. auto.
  - destruct (same_path (moved a) (moved b)) eqn:F; auto. apply same_path_eq in F. apply moved_injective in F.
    subst. rewrite <- E. symmetry. apply same_path_eq. auto.
Qed.

Lemma find_facts l k : find (map rentry l) (rcode k) = option_map (rename r) (find l k).
Proof.
  induction l as [|[k' v] l IH]; simpl; auto. unfold rentry; simpl. rewrite eqb_rcode. destruct (Nat.eqb k k'); auto.
Qed.

Lemma find_open o k : find (map ropen o) k = option_map (option_map (rename r)) (find o k).
Proof. induction o as [|[k' a] o IH]; simpl; auto. destruct (Nat.eqb k k'); auto. Qed.

Lemma maker_open o : map fst (map ropen o) = map fst o.
Proof. rewrite map_map. apply map_ext. auto. Qed.

Lemma made_inside_renamed s f : made_inside (rstate s) (rfact f) = made_inside s f.
Proof.
  transitivity (made_inside (State [] [] [] [] (open s) [] (moved (mark s))) (rfact f)).
  - unfold made_inside, maker. simpl. rewrite maker_open. reflexivity.
  - rewrite r_inside. reflexivity.
Qed.

Lemma holds_no_hole_renamed f v : holds_no_hole cells_of (rfact f) (rename r v) = holds_no_hole cells_of f v.
Proof.
  destruct f; simpl; auto. rewrite rename_cells. f_equal.
  induction (cells_of v) as [|c l IH]; simpl; auto. rewrite r_is_hole, IH. auto.
Qed.

Lemma told_renamed s f v :
  told improve cells_of (rstate s) (rfact f) (rename r v) = option_map rstate (told improve cells_of s f v).
Proof.
  unfold told. rewrite made_inside_renamed, holds_no_hole_renamed.
  destruct (made_inside s f && holds_no_hole cells_of f v)%bool; auto.
  rewrite <- rcode_fact. unfold tell_fact. simpl. rewrite find_facts.
  destruct (find (facts s) (fact_code f)) as [w|]; simpl; auto.
  rewrite improve_renamed. destruct (improve (fact_code f) w v) as [u|]; simpl; auto.
  rewrite eqb_rename. destruct (Nat.eqb u w); auto.
Qed.

Lemma same_check_renamed c c' : same_check (rpending c) (rpending c') = same_check c c'.
Proof. unfold same_check. simpl. apply same_path_moved. Qed.

Lemma remove_one_renamed c l : remove_one (rpending c) (map rpending l) = map rpending (remove_one c l).
Proof. induction l as [|x l IH]; simpl; auto. rewrite same_check_renamed. destruct (same_check x c); simpl; congruence. Qed.

Lemma still_kept_renamed s c : still_kept (rstate s) (rpending c) = still_kept s c.
Proof.
  unfold still_kept. simpl. induction (waiting s) as [|x l IH]; simpl; auto.
  rewrite same_check_renamed, eqb_code_rcode, IH. auto.
Qed.

Lemma woken_renamed s f : woken (rstate s) (rcode f) = map rpending (woken s f).
Proof.
  unfold woken. simpl. induction (waiting s) as [|x l IH]; simpl; auto.
  destruct (on x) as [g|]; simpl; rewrite IH; auto. rewrite eqb_rcode. destruct (Nat.eqb g f); auto.
Qed.

Lemma same_open_renamed a b : same_open (map ropen a) (map ropen b) = same_open a b.
Proof.
  revert b; induction a as [|[q x] a IH]; intros [|[q' y] b]; simpl; auto. rewrite eqb_code_option, IH. auto.
Qed.

Lemma inside_renamed q o c : inside q (map ropen o) (rpending c) = inside q o c.
Proof.
  unfold inside. simpl. rewrite !length_map, skipn_map.
  destruct (skipn (length (at_open c) - S (length o)) (at_open c)) as [|[q' a] rest]; simpl; auto.
  rewrite same_open_renamed. auto.
Qed.

Lemma kept_inside_renamed x q o l :
  kept_inside (moved x) q (map ropen o) (map rpending l) = option_map rcode (kept_inside x q o l).
Proof.
  induction l as [|c l IH]; simpl; auto. rewrite inside_renamed.
  destruct (on c) as [f|]; simpl; auto. rewrite r_since. destruct (inside q o c && negb (made_since x f))%bool; auto.
Qed.

Lemma agrees_renamed q a x : agrees declare q (rename r a) (rresult x) = agrees declare q a x.
Proof.
  destruct x as [b|d]; simpl; auto. rewrite join_renamed. destruct (join_of (declare q) b a); simpl; auto. apply eqb_rename.
Qed.

Lemma answer_ruled q us x : answer (Ruled q us) x = rresult x.
Proof. destruct x; auto. Qed.

Lemma asked_now_renamed q : asked_now declare (rquestion q) = asked_now declare q.
Proof. destruct q; auto. Qed.

(* The state operations a run takes. *)
Lemma rstate_with_place_advance s : rstate (with_place s (advance (place s))) = with_place (rstate s) (advance (place (rstate s))).
Proof. unfold rstate, with_place. simpl. rewrite moved_advance. auto. Qed.

Lemma rstate_closed s s1 : rstate (closed s s1) = closed (rstate s) (rstate s1).
Proof. unfold rstate, closed. simpl. rewrite moved_advance. auto. Qed.

Lemma rstate_undo s s1 : rstate (undo s s1) = undo (rstate s) (rstate s1).
Proof. unfold rstate, undo. simpl. rewrite !length_map, skipn_map. auto. Qed.

Lemma rstate_opened k a s : rstate (opened k a s) = opened k (option_map (rename r) a) (rstate s).
Proof. unfold rstate, opened. simpl. rewrite moved_begin. auto. Qed.

Lemma rstate_viewed s v : rstate (viewed s v) = viewed (rstate s) v.
Proof. auto. Qed.

Lemma rstate_back s s1 : rstate (back s s1) = back (rstate s) (rstate s1).
Proof. auto. Qed.

Lemma rstate_rescope s c : rstate (rescope s c) = rescope (rstate s) (rpending c).
Proof. unfold rstate, rescope. simpl. rewrite remove_one_renamed. auto. Qed.

Lemma rstate_readied s c : rstate (readied s c) = readied (rstate s) (rpending c).
Proof. unfold rstate, readied. simpl. rewrite remove_one_renamed. auto. Qed.

Lemma rstate_keep s q a f us :
  rstate (keep (with_place s (advance (place s))) (Pending q a f (scope s) (forces s) (open s) us (place s))) =
  keep (with_place (rstate s) (advance (place (rstate s))))
       (Pending q (rename r a) (option_map rcode f) (scope (rstate s)) (forces (rstate s)) (open (rstate s)) us (place (rstate s))).
Proof. unfold rstate, keep, with_place. simpl. rewrite moved_advance. auto. Qed.

(* ------------------------------------------------- what stays fixed *)

Lemma Forall_remove_one c l : Forall fixed_pending l -> Forall fixed_pending (remove_one c l).
Proof. induction 1; simpl; auto. destruct (same_check x c); auto. Qed.

Lemma Forall_filter_fixed (P : pending -> bool) l : Forall fixed_pending l -> Forall fixed_pending (filter P l).
Proof. induction 1; simpl; auto. destruct (P x); auto. Qed.

Lemma fixed_view sc us v : Forall fixed_binding sc -> view_of sc us = Some v -> Forall fixed_binding v.
Proof.
  intros F. revert v; induction us as [|l us IH]; simpl; intros v E.
  - inversion E. auto.
  - destruct (nth_error sc l) as [b|] eqn:N; [| discriminate]. destruct (view_of sc us) as [w|]; [| discriminate].
    inversion E; subst. constructor; auto. eapply Forall_forall; [exact F |]. eapply nth_error_In; eauto.
Qed.

Lemma fixed_told s f v s1 : fixed s -> told improve cells_of s f v = Some s1 -> fixed s1.
Proof.
  intros F e. destruct (tell_frame improve _ _ _ _ (told_tell improve cells_of _ _ _ _ e)) as [[Sc [Fo _]] [W _]].
  unfold fixed in *. rewrite Sc, Fo, W. auto.
Qed.

Ltac fixed_auto :=
  unfold fixed, fixed_pending, closed, undo, opened, viewed, back, rescope, readied, keep, with_place in *; simpl in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  repeat split; auto using Forall_remove_one.

(* ------------------------------------------------- the readings *)

Lemma fixed_nth sc l b : Forall fixed_binding sc -> nth_error sc l = Some b -> fixed_binding b.
Proof. intros F N. eapply Forall_forall; [exact F |]. eapply nth_error_In; eauto. Qed.

Ltac reading_done :=
  eexists; split; [reflexivity | split; [cbn; first [reflexivity | (eexists; split; [reflexivity | constructor])] | auto]].

Lemma reading_renamed s q o s1 :
  q <> NewCell Name -> fixed s -> reading improve final s q = Some (o, s1) ->
  exists o', reading improve final (rstate s) (rquestion q) = Some (o', rstate s1) /\ rout (answer q) o o' /\ fixed s1.
Proof.
  intros Nn F e. destruct q; simpl in e |- *; try discriminate; injection e as E1 E2; subst o s1.
  - rewrite <- rcode_fact, find_facts. destruct (find (facts s) (fact_code f)) as [w|]; simpl.
    + unfold at_least. rewrite improve_renamed. destruct (improve (fact_code f) v w) as [u|]; simpl.
      * rewrite eqb_rename. destruct (Nat.eqb u w); simpl; reading_done.
      * reading_done.
    + reading_done.
  - rewrite <- rcode_fact, find_facts. destruct (find (facts s) (fact_code f)) as [w|]; simpl.
    + rewrite final_renamed. destruct (final (fact_code f) w); simpl; reading_done.
    + reading_done.
  - reading_done.
  - destruct F as [Fs Fr]. eexists; split; [reflexivity | split; [cbn | split; auto]].
    unfold entry. simpl. destruct (nth_error (scope s) level) as [b|] eqn:N; simpl; auto.
    destruct (fixed_nth _ _ _ Fs N) as [Hb _]. rewrite Hb. auto.
  - destruct F as [Fs Fr]. eexists; split; [reflexivity | split; [cbn | split; auto]].
    unfold entry. simpl. destruct (nth_error (scope s) level) as [b|] eqn:N; simpl; auto.
    destruct (fixed_nth _ _ _ Fs N) as [_ [Hb _]]. destruct (value b); simpl in *; auto. inversion Hb as [Hv]. rewrite !Hv. auto.
  - destruct F as [Fs Fr]. eexists; split; [reflexivity | split; [cbn | split; auto]].
    unfold entry. simpl. destruct (nth_error (scope s) level) as [b|] eqn:N; simpl; auto.
    destruct (fixed_nth _ _ _ Fs N) as [_ [_ Hb]]. destruct (known b); simpl in *; auto. inversion Hb as [Hv]. rewrite !Hv. auto.
  - destruct F as [Fs [Ff Fw]]. eexists; split; [reflexivity | split; [simpl | split; auto]].
    destruct (find (forces s) slot) as [o|] eqn:E; simpl; auto. f_equal.
    assert (option_map (rename r) o = o) as Ho.
    { clear -Ff E. induction Ff as [|[c' o'] l Hx _ IH]; simpl in *; [discriminate |].
      destruct (Nat.eqb slot c'); [inversion E; subst; auto | auto]. }
    destruct o; simpl in *; auto. inversion Ho. rewrite H0. auto.
  - eexists; split; [| split; [simpl | fixed_auto]].
    + unfold maker. simpl. rewrite maker_open. rewrite rstate_with_place_advance. reflexivity.
    + destruct kind; [| contradiction]. unfold maker. rewrite r_cell. reflexivity.
Qed.

Lemma fixed_keep s q a f us :
  fixed s -> fixed (keep (with_place s (advance (place s))) (Pending q a f (scope s) (forces s) (open s) us (place s))).
Proof. intros [A [B C]]. unfold fixed, keep, with_place. simpl. repeat split; auto. constructor; auto. split; auto. Qed.

Lemma fixed_readied s c : fixed s -> fixed_pending c -> fixed (readied s c).
Proof.
  intros [A [B C]] [D E]. unfold fixed, readied. simpl. repeat split; auto.
  constructor; [split; auto | apply Forall_remove_one; auto].
Qed.

Lemma fixed_rescope s c : fixed s -> fixed_pending c -> fixed (rescope s c).
Proof. intros [A [B C]] [D E]. unfold fixed, rescope. simpl. repeat split; auto. apply Forall_remove_one; auto. Qed.

Lemma assumed_map q : option_map (rename r) (assumed (declare q)) = assumed (declare q).
Proof. destruct (assumed (declare q)) as [x|] eqn:E; simpl; auto. rewrite (assumed_fixed q x E). auto. Qed.

Ltac no_case := intros; match goal with H : renamed _ _ |- _ => inversion H end.

(* ------------------------------------------------- the simulation *)

Theorem renamed_runs_alike :
  forall s p o s1, run s p o s1 -> forall p', renamed p p' -> fixed s ->
  exists o', run (rstate s) p' o' (rstate s1) /\ rout rresult o o' /\ fixed s1.
Proof.
  apply (run_induction improve final cells_of rule declare
    (fun s p o s1 _ => forall p', renamed p p' -> fixed s ->
       exists o', run (rstate s) p' o' (rstate s1) /\ rout rresult o o' /\ fixed s1)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ => True)
    (fun s q o s1 _ => q <> NewCell Name -> fixed s ->
       exists o', asked (rstate s) (rquestion q) o' (rstate s1) /\ rout (answer q) o o' /\ fixed s1)
    (fun s q a o s1 _ => fixed s ->
       exists o', rounds (rstate s) q (option_map (rename r) a) o' (rstate s1) /\ rout rresult o o' /\ fixed s1)
    (fun s q us a o s1 _ => fixed s ->
       exists o', checked (rstate s) q us (rename r a) o' (rstate s1) /\ rout (fun x => x) o o' /\ fixed s1)
    (fun s cs o s1 _ => fixed s -> Forall fixed_pending cs ->
       exists o', wake (rstate s) (map rpending cs) o' (rstate s1) /\ rout (fun x => x) o o' /\ fixed s1)).
  (* run *)
  - intros s x p' Rn F. inversion Rn; subst. exists (Gives (rresult x)). split; [constructor | split; [reflexivity | auto]].
  - intros s q k x s1 o s2 N _ IH1 _ IH2 p' Rn F. inversion Rn as [|q0 k0 k' Nn Hk| |]; subst.
    destruct (IH1 Nn F) as [o1 [A1 [O1 F1]]]. simpl in O1; subst o1.
    destruct (IH2 _ (Hk x) F1) as [o2 [A2 [O2 F2]]].
    exists o2. split; [eapply run_ask; [rewrite asked_now_renamed; auto | exact A1 | exact A2] | auto].
  - intros s q k t0 s1 N _ IH p' Rn F. inversion Rn as [|q0 k0 k' Nn Hk| |]; subst.
    destruct (IH Nn F) as [o1 [A1 [[t' [E St]] F1]]]. subst o1.
    exists (Stops t'). split; [eapply run_ask_stops; [rewrite asked_now_renamed; auto | exact A1] | split; [eexists; split; eauto | auto]].
  - intros s q k o s1 N _ IH p' Rn F. inversion Rn as [|q0 k0 k' Nn Hk| |]; subst.
    assert (fixed (with_place s (advance (place s)))) as Fw by fixed_auto.
    destruct (IH _ (Hk (Refused not_yet)) Fw) as [o1 [A1 [O1 F1]]]. rewrite rstate_with_place_advance in A1.
    exists o1. split; [eapply run_ask_not_yet; [rewrite asked_now_renamed; auto | exact A1] | auto].
  - intros s f v k s1 s2 o s3 e _ IH1 _ IH2 p' Rn F. inversion Rn as [| |f0 v0 k0 k' Hk|]; subst.
    pose proof (told_renamed s f v) as T. rewrite e in T. simpl in T.
    pose proof (fixed_told s f v s1 F e) as F1.
    assert (Forall fixed_pending (woken s1 (fact_code f))) as Fk by (apply Forall_filter_fixed; apply F1).
    destruct (IH1 F1 Fk) as [o1 [W [O1 F2]]]. simpl in O1; subst o1.
    destruct (IH2 _ Hk F2) as [o3 [A3 [O3 F3]]].
    exists o3. split; [eapply run_tell; [exact T | rewrite <- rcode_fact, woken_renamed; exact W | exact A3] | auto].
  - intros s f v k s1 t0 s2 e _ IH1 p' Rn F. inversion Rn as [| |f0 v0 k0 k' Hk|]; subst.
    pose proof (told_renamed s f v) as T. rewrite e in T. simpl in T.
    pose proof (fixed_told s f v s1 F e) as F1.
    assert (Forall fixed_pending (woken s1 (fact_code f))) as Fk by (apply Forall_filter_fixed; apply F1).
    destruct (IH1 F1 Fk) as [o1 [W [[t' [E St]] F2]]]. subst o1.
    exists (Stops t'). split; [eapply run_tell_wake_stops; [exact T | rewrite <- rcode_fact, woken_renamed; exact W] | split; [eexists; split; eauto | auto]].
  - intros s f v k e p' Rn F. inversion Rn as [| |f0 v0 k0 k' Hk|]; subst.
    pose proof (told_renamed s f v) as T. rewrite e in T. simpl in T.
    exists (Stops (Conflict (fact_code (rfact f)) (rename r v) (place (rstate s)))).
    split; [apply run_tell_refused; exact T | split; [| auto]].
    eexists; split; [reflexivity |]. rewrite <- rcode_fact. apply rstop_told.
  - intros s q us a k s1 o s2 Z _ IH1 _ IH2 p' Rn F. inversion Rn as [| | |q0 us0 a0 k0 k' Hk]; subst.
    destruct (IH1 F) as [o1 [C [O1 F1]]]. simpl in O1; subst o1.
    destruct (IH2 _ Hk F1) as [o2 [A2 [O2 F2]]].
    exists o2. split; [eapply run_check; eauto | auto].
  - intros s q us a k t0 s1 Z _ IH p' Rn F. inversion Rn as [| | |q0 us0 a0 k0 k' Hk]; subst.
    destruct (IH F) as [o1 [C [[t' [E St]] F1]]]. subst o1.
    exists (Stops t'). split; [eapply run_check_stops; eauto | split; [eexists; split; eauto | auto]].
  - intros s q us a k o s1 Z _ IH p' Rn F. inversion Rn as [| | |q0 us0 a0 k0 k' Hk]; subst.
    destruct (IH _ Hk (fixed_keep s q a None us F)) as [o1 [A1 [O1 F1]]]. rewrite rstate_keep in A1.
    exists o1. split; [eapply run_check_later; [exact Z | exact A1] | auto].
  - no_case.
  - no_case.
  - no_case.
  - no_case.
  - no_case.
  - no_case.
  - no_case.
  - no_case.
  (* tried and labels: no attempt is renamed *)
  - intros; exact I.
  - intros; exact I.
  - intros; exact I.
  - intros; exact I.
  - intros; exact I.
  - intros; exact I.
  - intros; exact I.
  (* asked *)
  - intros s q o s1 e Nn F. destruct (reading_renamed s q o s1 Nn F e) as [o' [E [O F1]]].
    exists o'. split; [apply asked_here; exact E | auto].
  - intros s q us v x s1 Vs n Hr IH Ks _ F.
    assert (fixed (viewed s v)) as Fv by (destruct F as [A [B C]]; split; [eapply fixed_view; eauto | split; auto]).
    destruct (IH Fv) as [o1 [Rd [O1 F1]]]. simpl in O1; subst o1.
    rewrite rstate_viewed, assumed_map in Rd.
    assert (refused (rresult x) = refused x) as Rf by (destruct x; auto).
    exists (Gives (match rresult x with Ok w => if passes (declare q) w then Ok w else Refused not_passed | _ => rresult x end)).
    split; [| split].
    + replace (rstate (if refused x then undo s (closed s s1) else closed s s1))
        with (if refused (rresult x) then undo (rstate s) (closed (rstate s) (rstate s1)) else closed (rstate s) (rstate s1))
        by (rewrite Rf; destruct (refused x); [rewrite rstate_undo, rstate_closed | rewrite rstate_closed]; auto).
      eapply asked_ruled; [exact Vs | simpl; rewrite find_open, n; reflexivity | exact Rd |].
      intros Rr. rewrite Rf in Rr. simpl. rewrite <- moved_begin, kept_inside_renamed, (Ks Rr). reflexivity.
    + simpl. destruct x as [w|d]; simpl; auto. rewrite passes_renamed. destruct (passes (declare q) w); auto.
    + destruct (refused x); fixed_auto.
  - intros s q us v d s1 c Vs n Hr IH Kc _ F.
    assert (fixed (viewed s v)) as Fv by (destruct F as [A [B C]]; split; [eapply fixed_view; eauto | split; auto]).
    destruct (IH Fv) as [o1 [Rd [O1 F1]]]. simpl in O1; subst o1.
    rewrite rstate_viewed, assumed_map in Rd.
    exists (Stops (Waits (rcode c))). split; [| split; [eexists; split; [reflexivity | constructor] | fixed_auto]].
    rewrite rstate_undo, rstate_closed.
    eapply asked_ruled_unsettled; [exact Vs | simpl; rewrite find_open, n; reflexivity | exact Rd |].
    simpl. rewrite <- moved_begin, kept_inside_renamed, Kc. reflexivity.
  - intros s q us v t0 s1 Vs n Hr IH _ F.
    assert (fixed (viewed s v)) as Fv by (destruct F as [A [B C]]; split; [eapply fixed_view; eauto | split; auto]).
    destruct (IH Fv) as [o1 [Rd [[t' [E St]] F1]]]. subst o1.
    rewrite rstate_viewed, assumed_map in Rd.
    exists (Stops t'). split; [| split; [eexists; split; eauto | fixed_auto]].
    rewrite rstate_undo, rstate_closed.
    eapply asked_ruled_stops; [exact Vs | simpl; rewrite find_open, n; reflexivity | exact Rd].
  - intros s q us v a Vs e _ F. exists (Gives (Ok (rename r a))).
    split; [rewrite rstate_with_place_advance; eapply asked_cycle; [exact Vs | simpl; rewrite find_open, e; reflexivity] |].
    split; [reflexivity | fixed_auto].
  - intros s q us v Vs e _ F. exists (Gives (Refused asks_itself)).
    split; [rewrite rstate_with_place_advance; eapply asked_cycle_refused; [exact Vs | simpl; rewrite find_open, e; reflexivity] |].
    split; [reflexivity | fixed_auto].
  - intros s q us Vs _ F. exists (Gives (Refused no_entry)).
    split; [rewrite rstate_with_place_advance; apply asked_no_view; exact Vs |].
    split; [reflexivity | fixed_auto].
  (* rounds *)
  - intros s q a x s1 H IH M F.
    assert (fixed (opened (key_of q (scope s)) a s)) as Fo by fixed_auto.
    destruct (IH _ (rules_renamed q) Fo) as [o1 [A [O F1]]]. simpl in O; subst o1. rewrite rstate_opened in A.
    exists (Gives (rresult x)). split; [apply rounds_found; [exact A |] | split; [reflexivity | auto]].
    destruct a as [y|], x as [w|d]; simpl in *; auto. rewrite join_renamed, M. reflexivity.
  - intros s q x v s1 y o s2 H IH J N Ks _ IH2 F.
    assert (fixed (opened (key_of q (scope s)) (Some x) s)) as Fo by fixed_auto.
    destruct (IH _ (rules_renamed q) Fo) as [o1 [A [O F1]]]. simpl in O; subst o1. rewrite rstate_opened in A.
    destruct (IH2 F) as [o2 [A2 [O2 F2]]].
    exists o2. split; [| auto].
    eapply rounds_again; [exact A | rewrite join_renamed, J; reflexivity | intros E; apply rename_injective in E; auto | | exact A2].
    simpl. rewrite <- moved_begin, kept_inside_renamed, Ks. reflexivity.
  - intros s q x v s1 y c H IH J N Kc F.
    assert (fixed (opened (key_of q (scope s)) (Some x) s)) as Fo by fixed_auto.
    destruct (IH _ (rules_renamed q) Fo) as [o1 [A [O F1]]]. simpl in O; subst o1. rewrite rstate_opened in A.
    exists (Stops (Waits (rcode c))). split; [| split; [eexists; split; [reflexivity | constructor] | auto]].
    eapply rounds_unsettled; [exact A | rewrite join_renamed, J; reflexivity | intros E; apply rename_injective in E; auto |].
    simpl. rewrite <- moved_begin, kept_inside_renamed, Kc. reflexivity.
  - intros s q a t0 s1 H IH F.
    assert (fixed (opened (key_of q (scope s)) a s)) as Fo by fixed_auto.
    destruct (IH _ (rules_renamed q) Fo) as [o1 [A [[t' [E St]] F1]]]. subst o1. rewrite rstate_opened in A.
    exists (Stops t'). split; [apply rounds_stops; exact A | split; [eexists; split; eauto | auto]].
  (* checked *)
  - intros s q us a x s1 _ IH G F. destruct (IH ltac:(discriminate) F) as [o1 [A [O F1]]]. simpl in O; subst o1.
    change (rquestion (Ruled q us)) with (Ruled q us) in A. rewrite answer_ruled in A.
    exists (Gives (Ok 0)). split; [eapply checked_now; [exact A | rewrite agrees_renamed; exact G] | split; [reflexivity | auto]].
  - intros s q us a x s1 _ IH G F. destruct (IH ltac:(discriminate) F) as [o1 [A [O F1]]]. simpl in O; subst o1.
    change (rquestion (Ruled q us)) with (Ruled q us) in A. rewrite answer_ruled in A.
    exists (Stops (Conflict q (rename r a) (place (rstate s)))).
    split; [eapply checked_fails; [exact A | rewrite agrees_renamed; exact G] | split; [| auto]].
    eexists; split; [reflexivity | apply rstop_checked].
  - intros s q us a f s1 _ IH F. destruct (IH ltac:(discriminate) F) as [o1 [A [[t' [E St]] F1]]]. subst o1. inversion St; subst.
    change (rquestion (Ruled q us)) with (Ruled q us) in A.
    exists (Gives (Ok 0)). split; [rewrite rstate_keep; eapply checked_kept; exact A | split; [reflexivity | apply fixed_keep; auto]].
  - intros s q us a t0 s1 _ IH Nw F. destruct (IH ltac:(discriminate) F) as [o1 [A [[t' [E St]] F1]]]. subst o1.
    change (rquestion (Ruled q us)) with (Ruled q us) in A.
    exists (Stops t'). split; [apply checked_stops; [exact A |] | split; [eexists; split; eauto | auto]].
    intros g E. subst t'. inversion St; subst. eapply Nw; eauto.
  (* wake *)
  - intros s F Fc. exists (Gives (Ok 0)). split; [constructor | split; [reflexivity | auto]].
  - intros s c cs o s1 Ni _ IH F Fc. inversion Fc as [|? ? Fp Fcs]; subst.
    destruct (IH F Fcs) as [o' [W [O F1]]]. exists o'. cbn [map].
    split; [apply wake_gone; [rewrite still_kept_renamed; auto | exact W] | auto].
  - intros s c cs o s1 I Z _ IH F Fc. inversion Fc as [|? ? Fp Fcs]; subst.
    destruct (IH (fixed_readied s c F Fp) Fcs) as [o' [W [O F1]]]. rewrite rstate_readied in W. exists o'. cbn [map].
    split; [apply wake_ready; [rewrite still_kept_renamed; auto | exact Z | exact W] | auto].
  - intros s c cs s1 o s2 I Z _ IH1 _ IH2 F Fc. inversion Fc as [|? ? Fp Fcs]; subst.
    destruct (IH1 (fixed_rescope s c F Fp)) as [o1 [C [O F1]]]. simpl in O; subst o1. rewrite rstate_rescope in C.
    assert (fixed (back s s1)) as Fb by fixed_auto.
    destruct (IH2 Fb Fcs) as [o2 [W [O2 F2]]]. rewrite rstate_back in W. exists o2. cbn [map].
    split; [eapply wake_some; [rewrite still_kept_renamed; auto | exact Z | exact C | exact W] | auto].
  - intros s c cs t0 s1 I Z _ IH F Fc. inversion Fc as [|? ? Fp Fcs]; subst.
    destruct (IH (fixed_rescope s c F Fp)) as [o1 [C [[t' [E St]] F1]]]. subst o1. rewrite rstate_rescope in C.
    exists (Stops t'). cbn [map]. rewrite rstate_back.
    split; [eapply wake_stops; [rewrite still_kept_renamed; auto | exact Z | exact C] | split; [eexists; split; eauto | fixed_auto]].
Qed.

(* A question asked again where every cell its first answer made is
   renamed gives the renamed answer and the renamed store. *)
Theorem asked_again s q us o s1 :
  run s (Ask (Ruled q us) Ret) o s1 -> fixed s ->
  exists o', run (rstate s) (Ask (Ruled q us) Ret) o' (rstate s1) /\ rout rresult o o'.
Proof.
  intros H F.
  assert (renamed (Ask (Ruled q us) Ret) (Ask (Ruled q us) Ret)) as Rn.
  { apply (renamed_ask (Ruled q us) Ret Ret); [discriminate |]. intros x. rewrite answer_ruled. constructor. }
  destruct (renamed_runs_alike _ _ _ _ H _ Rn F) as [o' [A [O _]]]. eauto.
Qed.

End Fresh.
