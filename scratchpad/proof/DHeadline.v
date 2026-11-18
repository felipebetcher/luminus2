(* It serves every case that can be written, over the design.

   A behaviour of a rule: any decision tree over the readings (a reading
   may stop it, where what it needs is not there), ending in what to tell,
   how many cells to make and what to answer. `every_behaviour_is_a_program`:
   on a store with no check kept, every behaviour is a program of the
   verbs that does exactly what the behaviour does: it stops where the
   behaviour stops, and otherwise tells what it tells, makes the cells and
   gives the answer. With checks kept, a tell also wakes them, which
   `Wakes.v` describes. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore.
Import ListNotations.

Inductive behaviour :=
  | Read (q : question) (next : result -> behaviour)
  | Finish (answer : result) (tells : list (fact * nat)) (made : nat).

Definition pure (q : question) : Prop := match q with Ruled _ _ | NewCell _ => False | _ => True end.

Inductive pure_reads : behaviour -> Prop :=
  | pure_read q next : pure q -> (forall r, pure_reads (next r)) -> pure_reads (Read q next)
  | pure_finish a ws n : pure_reads (Finish a ws n).

Section Headline.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Inductive ends := Stopped (t : stop) | Finished (a : result) (ws : list (fact * nat)) (n : nat).

Fixpoint ending (b : behaviour) (s : state) : ends :=
  match b with
  | Read q next =>
      match reading improve final s q with
      | Some (Gives r, _) => ending (next r) s
      | Some (Stops t, _) => Stopped t
      | None => Stopped Bounded
      end
  | Finish a ws n => Finished a ws n
  end.

Fixpoint tells (ws : list (fact * nat)) (k : prog) : prog :=
  match ws with [] => k | (f, v) :: rest => Tell f v (tells rest k) end.

Fixpoint news (n : nat) (k : prog) : prog := match n with 0 => k | S n => Ask (NewCell Hole) (fun _ => news n k) end.

Fixpoint program (b : behaviour) : prog :=
  match b with Read q next => Ask q (fun r => program (next r)) | Finish a ws n => tells ws (news n (Ret a)) end.

Fixpoint told_all (s : state) (ws : list (fact * nat)) : option state :=
  match ws with
  | [] => Some s
  | (f, v) :: rest =>
      match told improve cells_of s f v with Some s1 => told_all s1 rest | None => None end
  end.

Lemma pure_asked_now q : pure q -> asked_now declare q = true.
Proof. destruct q; simpl; intros P; try contradiction; reflexivity. Qed.

Lemma pure_reading s q o s1 : pure q -> reading improve final s q = Some (o, s1) -> s1 = s.
Proof. destruct q; simpl; intros P e; try contradiction; inversion e; auto. Qed.

Lemma tells_run ws : forall s s1 k o s2,
  waiting s = [] -> told_all s ws = Some s1 -> run improve final cells_of rule declare s1 k o s2 ->
  run improve final cells_of rule declare s (tells ws k) o s2.
Proof.
  induction ws as [|[f v] ws IH]; simpl; intros s s1 k o s2 W T R.
  - inversion T; subst; auto.
  - destruct (told improve cells_of s f v) as [s'|] eqn:e; [| discriminate].
    destruct (tell_frame improve s (fact_code f) v s' (told_tell improve cells_of s f v s' e)) as [_ [Ws _]].
    eapply run_tell; [eauto | replace (woken s' (fact_code f)) with (@nil pending) by (unfold woken; rewrite Ws, W; auto); apply wake_none |].
    eapply IH; eauto. congruence.
Qed.

Lemma news_run n : forall s k o s2,
  run improve final cells_of rule declare (with_place s (Nat.iter n advance (place s))) k o s2 -> run improve final cells_of rule declare s (news n k) o s2.
Proof.
  induction n as [|n IH]; simpl; intros s k o s2 H.
  - destruct s; exact H.
  - eapply run_ask; [reflexivity | apply asked_here; reflexivity |]. apply IH. simpl. rewrite <- Nat.iter_succ_r. exact H.
Qed.

Theorem every_behaviour_is_a_program b s :
  pure_reads b -> waiting s = [] ->
  match ending b s with
  | Stopped t => run improve final cells_of rule declare s (program b) (Stops t) s
  | Finished a ws n => forall s1, told_all s ws = Some s1 ->
      run improve final cells_of rule declare s (program b) (Gives a) (with_place s1 (Nat.iter n advance (place s1)))
  end.
Proof.
  intros P W. induction P as [q next Q _ IH | a ws n]; simpl.
  - destruct (reading improve final s q) as [[o s1]|] eqn:e.
    + pose proof (pure_reading s q o s1 Q e) as E. subst s1.
      destruct o as [r|t].
      * specialize (IH r). destruct (ending (next r) s); [eapply run_ask; [apply pure_asked_now; exact Q | apply asked_here; eauto | auto] |].
        intros s1 T. eapply run_ask; [apply pure_asked_now; exact Q | apply asked_here; eauto | apply IH; auto].
      * apply run_ask_stops; [apply pure_asked_now; exact Q | apply asked_here; auto].
    + destruct q; simpl in Q, e; try contradiction; discriminate.
  - intros s1 T. eapply tells_run; eauto. apply news_run. destruct s1; constructor.
Qed.

End Headline.
