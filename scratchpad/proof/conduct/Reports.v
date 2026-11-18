(* Where a refusal is reported, over the design.

   A refusal of a check reaches whoever's program woke the check: a tell,
   or an attempt as it ends and wakes the checks it set aside. So it is
   reported at the right block exactly where a check of one block is
   never woken by another block's program.

   The design gives one half, by its rules:
   - an attempt runs its body with the checks kept before it set aside,
     so inside a block's attempt only the block's own checks are woken
     (`set_aside`);
   - an attempt settles: it does not end with a check of its own still
     kept (`run_attempt_ok` requires none; `run_attempt_unsettled` stops
     with its wait). So no check of a block outlives the block's attempt.

   The conductor gives the other half. The only checks of one block that
   another's program wakes are the conductor's checks of whole blocks,
   kept where a block waited. Their rule tries the block and tells its
   verdict as a fact of its own:
   - `block_check_never_refuses`: such a check holds or stops, whatever
     the block's verdict;
   - `waking_blocks_never_refuses`: so waking any of them gives no
     refusal to the tell or the attempt that woke them.

   Together: every refusal of a check is received inside the block whose
   program made the check, in every order of blocks. Its place is the
   check's own: a check woken runs under the contexts it was kept with
   (`rescope`), and a rule reads its place from the context in force
   (#1038, `boundary/Intake.v`, `place_in_force`,
   `kept_check_keeps_its_place`).

   Conditions on the conductor's questions: their rule is an attempt of
   the block followed by the telling of its verdict; their answer is 0,
   which passes and joins with itself; they assume 0 where they meet
   themselves, and nothing else is open for them. *)
From Stdlib Require Import List Arith.
From Proof Require Import Design.
Import ListNotations.

(* The verdict of a block, as the fact it is told to. *)
Definition verdict (r : result) := match r with Ok _ => 1 | Refused d => 2 + d end.

(* What the conductor's rule does once the block is tried. *)
Definition tells (f : nat) (r : result) : prog := Tell f (verdict r) (fun _ => Ret (Ok 0)).

Section Reports.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable rule : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.

Local Abbreviation run := (run improve final rule declare).
Local Abbreviation asked := (asked improve final rule declare).
Local Abbreviation rounds := (rounds improve final rule declare).
Local Abbreviation checked := (checked improve final rule declare).
Local Abbreviation wake := (wake improve final rule declare).

(* The conductor's questions: one for each block. *)
Variable conducts : nat -> Prop.
Variable verdict_of : nat -> nat.
Hypothesis tries_and_tells : forall g q, conducts q -> exists body, rule g q = Attempt body (tells (verdict_of q)).
Hypothesis declared_holding : forall q, conducts q ->
  join_of (declare q) 0 0 = Some 0 /\ passes (declare q) 0 = true /\ assumed (declare q) = Some 0.

Definition holds_or_stops (o : outcome) := o = Gives (Ok 0) \/ exists t, o = Stops t.

Lemma tells_ends f r s o s1 : run s (tells f r) o s1 -> o = Gives (Ok 0).
Proof.
  intros H. unfold tells in H.
  inversion H; subst; match goal with R : Design.run _ _ _ _ _ (Ret _) _ _ |- _ => inversion R; subst; auto end.
Qed.

Lemma attempt_ends body f s o s1 : run s (Attempt body (tells f)) o s1 -> holds_or_stops o.
Proof.
  intros H. inversion H; subst;
    try (left; eapply tells_ends; eassumption); right; eexists; eauto.
Qed.

Lemma rule_ends q g s o s1 : conducts q -> run s (rule g q) o s1 -> holds_or_stops o.
Proof. intros C R. destruct (tries_and_tells g q C) as [body e]. rewrite e in R. eapply attempt_ends; eauto. Qed.

Lemma rounds_ends q s o s1 : conducts q -> rounds s q (Some 0) o s1 -> holds_or_stops o.
Proof.
  intros C H. destruct (declared_holding q C) as [J _].
  inversion H as [s' q' a r s1' R M | s' q' x v s1' y o' s2 R Jv N R2 | s' q' a t s1' R]; subst.
  - destruct (rule_ends _ _ _ _ _ C R) as [e|[t e]]; inversion e; subst. left. auto.
  - destruct (rule_ends _ _ _ _ _ C R) as [e|[t e]]; inversion e; subst.
    rewrite J in Jv. inversion Jv; subst. contradiction.
  - right. eauto.
Qed.

Definition open_holding (s : state) := forall q, conducts q -> find (open s) q = None \/ find (open s) q = Some (Some 0).

Lemma asked_ends q s o s1 : conducts q -> open_holding s -> asked s (Ruled q) o s1 -> holds_or_stops o.
Proof.
  intros C O H. destruct (declared_holding q C) as [J [P A]].
  inversion H as [s' q' o' s1' E | s' q' r s1' N R | s' q' t s1' N R | s' q' a F | s' q' F]; subst.
  - discriminate.
  - rewrite A in R. destruct (rounds_ends _ _ _ _ C R) as [e|[t e]]; inversion e; subst.
    rewrite P. left. auto.
  - right. eauto.
  - destruct (O q C) as [e|e]; rewrite e in F; inversion F; subst. left. auto.
  - destruct (O q C) as [e|e]; rewrite e in F; discriminate.
Qed.

(* The conductor's check of a block holds or stops, whatever the block's
   verdict. *)
Theorem block_check_never_refuses q s o s1 :
  conducts q -> open_holding s -> checked s q 0 o s1 -> o = Gives (Ok 0) \/ o = Stops Bounded.
Proof.
  intros C O H. destruct (declared_holding q C) as [J _].
  inversion H as [s' q' a b s1' R | s' q' a d s1' R | s' q' a f s1' R | s' q' a s1' R]; subst.
  - destruct (asked_ends _ _ _ _ C O R) as [e|[t e]]; inversion e; subst.
    rewrite J. simpl. left. auto.
  - destruct (asked_ends _ _ _ _ C O R) as [e|[t e]]; discriminate.
  - left. auto.
  - right. auto.
Qed.

Lemma asked_open s q o s1 : asked s q o s1 -> open s1 = open s.
Proof.
  intros H. inversion H as [s' q' o' s1' E | s' q' r s1' N R | s' q' t s1' N R | s' q' a F | s' q' F]; subst; auto.
  - destruct q; simpl in E; inversion E; subst; auto.
  - destruct (refused r); auto.
Qed.

Lemma checked_open s q a o s1 : checked s q a o s1 -> open s1 = open s.
Proof. intros H. inversion H; subst; eauto using asked_open. Qed.

Definition blocks_kept (cs : list pending) := Forall (fun c => conducts (of_question c) /\ told_answer c = 0) cs.

(* Waking the conductor's checks gives no refusal to whoever woke them. *)
Theorem waking_blocks_never_refuses cs : forall s o s1,
  blocks_kept cs -> open_holding s -> wake s cs o s1 -> o = Gives (Ok 0).
Proof.
  induction cs as [|c cs IH]; intros s o s1 B O H;
    inversion H as [s' | s' c' cs' s2 o' s3 K W | s' c' cs' d s2 o' s3 K W]; subst; auto;
    inversion B as [|x y [C T] B']; subst;
    assert (O' : open_holding (rescope s c)) by (unfold open_holding, rescope; simpl; apply O).
  - apply (IH (restore s s2) o s1); auto.
    unfold open_holding, restore. simpl. rewrite (checked_open _ _ _ _ _ K). apply O'.
  - exfalso. rewrite T in K.
    destruct (block_check_never_refuses _ _ _ _ C O' K) as [e|e]; discriminate.
Qed.

End Reports.
