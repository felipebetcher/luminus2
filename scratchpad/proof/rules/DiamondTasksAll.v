(* The diamond for every rule, `diamond_tasks` (Diamond.v), is false on
   the machine where a read leaves out a round's layer for facts not made
   inside the round.

   That fix leaves out the round's own layer, but not a trial opened in
   the round. A trial is seen through, so a task in it tells a fact made
   in the frame around the round into the trial's layer, judged against
   the trial and the round only (`upto_round`); and a read in the trial
   keeps the trial's layer, since the trial is no round. Where the
   trial's value and the frame's refuse each other, the read keeps the
   inner value alone (`held_in`), and sees less than before the tell.

   The machine below is reached from a conductor in nineteen steps.
   Values of the one fact are sets of three bits, the first two of which
   conflict (`improve`).
   - The block's rule opens its try, tells the block's fact {A}, and
     checks question 1, which assumes something of itself: its rule runs
     in a round [R].
   - [R]'s rule makes a hole, puts it in force, checks question 2 of
     stage 1 (an item of the try) and waits on the hole. The try,
     settled, chooses the item; question 2's rule, at stage 1, fills the
     hole and reaches an attempt, so it waits to open a trial. [R]'s rule
     wakes and answers 1, which moves what it assumed, so [R] throws;
     settled on itself, [R] opens the trial [X] for the waiting attempt.
   - In [X] the attempt's body checks question 4 (stage 0, a task beside
     it), whose rule asks for at least {A}, and the body tells {B}.
   From there:
   - the ask for at least {A} reads {A} from the try ([R]'s layer left
     out, [X]'s empty), so it passes;
   - the tell of {B} is judged against [X] and [R] only: it fits, and [X]
     holds {B}.
   After the tell the read joins {A} from the try with {B} from [X], which
   refuse, keeps {B}, and the ask is blocked. One side has a task asking
   for at least {A} after any step or none; the other has none.
   `diamond_tasks_false` says it with no assumption, and
   `diamond_tasks_inconsistent` derives False from Diamond.v's admitted
   `diamond_tasks`. *)
From Stdlib Require Import List Arith Bool Permutation.
From Proof Require Import Design Machine Invariants Independence Alike Respect Diamond.
Import ListNotations.

(* ------------------------------------------------------------ the rules *)

(* A value is a set of three bits, A, B and C (1, 2 and 4); A and B
   conflict. The join is the union where it holds no conflict; a value
   joined with itself is itself. *)
Definition bad (a : nat) := Nat.testbit a 0 && Nat.testbit a 1.
Definition improve (f a b : nat) : option nat :=
  if Nat.eqb a b then Some a else if bad (Nat.lor a b) then None else Some (Nat.lor a b).
Definition final (f v : nat) := false.
Definition cells_of (v : nat) : list nat := [].

(* The block's question is 0; its fact is told in its try. *)
Definition block_key := key_of 0 [].
Definition fact_told := Owned block_key 0.

(* 0: the block's rule; 1: a question that assumes 0 of itself, so runs
   in a round; 2: a question of stage 1, checked; 4: a question checked
   beside the trial's body. *)
Definition rule (q : nat) : prog :=
  match q with
  | 0 => Attempt (Tell fact_told 1 (Check 1 [] 0 (Ret (Ok 0)))) (fun _ => Ret (Ok 0))
  | 1 => Ask (NewCell Hole) (fun r => match r with
           | Ok h => Put (Context 0 (Some h)) (Check 2 [] 0 (Ask (AtLeast (Made h) 1) (fun _ => Ret (Ok 1)))) (fun _ => Ret (Ok 1))
           | _ => Ret (Ok 1) end)
  | 2 => Ask (InForce 0) (fun r => match r with
           | Ok c => Tell (Made (pred c)) 1
                       (Attempt (Check 4 [] 0 (Tell fact_told 2 (Ask Depth (fun _ => Ask Depth (fun _ => Ret (Ok 0))))))
                                (fun _ => Ret (Ok 0)))
           | _ => Ret (Ok 0) end)
  | 4 => Ask (AtLeast fact_told 1) (fun _ => Ask Depth (fun _ => Ret (Ok 0)))
  | _ => Ret (Ok 0)
  end.
Definition declare (q : nat) : declared :=
  Declared One (fun a b => Some (Nat.max a b)) (fun _ => true) (match q with 1 => Some 0 | _ => None end)
           (match q with 2 => 1 | _ => 0 end).

Definition good a b := Nat.eqb a b || negb (bad (Nat.lor a b)).

Lemma bad_mono x y : bad x = true -> bad (Nat.lor x y) = true.
Proof. unfold bad. intro H. apply andb_true_iff in H as [H0 H1]. rewrite !Nat.lor_spec, H0, H1. reflexivity. Qed.

Lemma good_comm x y : good x y = good y x.
Proof. unfold good. rewrite Nat.eqb_sym, Nat.lor_comm. reflexivity. Qed.

Lemma good_bad a b c : bad (Nat.lor a (Nat.lor b c)) = true -> good a b && good (Nat.lor a b) c = true -> a = b /\ b = c.
Proof.
  intros B H. apply andb_true_iff in H as [H1 H2]. unfold good in *.
  apply orb_true_iff in H2 as [H2 | H2].
  - apply Nat.eqb_eq in H2. rewrite Nat.lor_assoc, H2, Nat.lor_diag in B.
    apply orb_true_iff in H1 as [H1 | H1].
    + apply Nat.eqb_eq in H1. subst. rewrite Nat.lor_diag. split; reflexivity.
    + rewrite H2, B in H1. discriminate.
  - rewrite <- Nat.lor_assoc, B in H2. discriminate.
Qed.

Lemma good_assoc a b c : good a b && good (Nat.lor a b) c = good b c && good a (Nat.lor b c).
Proof.
  destruct (bad (Nat.lor a (Nat.lor b c))) eqn:B.
  - destruct (good a b && good (Nat.lor a b) c) eqn:L.
    + destruct (good_bad a b c B L) as [-> ->]. unfold good. rewrite !Nat.lor_diag, !Nat.eqb_refl. reflexivity.
    + symmetry. apply not_true_iff_false. intro R. apply not_true_iff_false in L. apply L.
      assert (B' : bad (Nat.lor c (Nat.lor b a)) = true) by (rewrite Nat.lor_comm, (Nat.lor_comm b a), <- Nat.lor_assoc; assumption).
      assert (R' : good c b && good (Nat.lor c b) a = true).
      { rewrite (good_comm c b), (Nat.lor_comm c b), (good_comm _ a). exact R. }
      destruct (good_bad c b a B' R') as [-> ->]. unfold good. rewrite !Nat.lor_diag, !Nat.eqb_refl. reflexivity.
  - assert (F : forall x y, bad (Nat.lor x y) = false -> good x y = true) by (intros x y E; unfold good; rewrite E, orb_true_r; reflexivity).
    assert (Hab : bad (Nat.lor a b) = false).
    { destruct (bad (Nat.lor a b)) eqn:E; [| reflexivity]. rewrite <- B, Nat.lor_assoc. symmetry. apply bad_mono. assumption. }
    assert (Hbc : bad (Nat.lor b c) = false).
    { destruct (bad (Nat.lor b c)) eqn:E; [| reflexivity]. rewrite <- B, Nat.lor_comm. symmetry. apply bad_mono. assumption. }
    rewrite (F a b Hab), (F b c Hbc), (F a (Nat.lor b c) B), (F (Nat.lor a b) c); [reflexivity |]. rewrite <- Nat.lor_assoc. assumption.
Qed.

Lemma laws : join_laws improve.
Proof.
  assert (G : forall f a b, improve f a b = if good a b then Some (Nat.lor a b) else None).
  { intros f a b. unfold improve, good. destruct (Nat.eqb a b) eqn:E; simpl.
    - apply Nat.eqb_eq in E. subst. rewrite Nat.lor_diag. reflexivity.
    - destruct (bad (Nat.lor a b)); reflexivity. }
  split; [| split].
  - intros f a. rewrite G. unfold good. rewrite Nat.eqb_refl, Nat.lor_diag. reflexivity.
  - intros f a b. rewrite !G. unfold good. rewrite Nat.eqb_sym, Nat.lor_comm. reflexivity.
  - intros f a b c. rewrite (G f a b), (G f b c). pose proof (good_assoc a b c) as A.
    destruct (good a b), (good b c); simpl in *; rewrite ?G, ?Nat.lor_assoc; try reflexivity;
      destruct (good (Nat.lor a b) c), (good a (Nat.lor b c)); simpl in A; congruence.
Qed.

Lemma kept : final_is_kept improve final.
Proof. intros f v w u H. discriminate. Qed.

(* ------------------------------------------------------------ the machine *)

Local Abbreviation enabled := (enabled improve final cells_of rule declare).
Local Abbreviation reached := (reached improve final cells_of rule declare).
Local Abbreviation step_task := (step_task improve final cells_of rule declare).

(* The [k]th step enabled, or nothing. *)
Definition pick (m : machine) (k : nat) := nth k (enabled m) m.

(* Each step of a walk is one of those enabled. *)
Fixpoint walk_ok (l : list nat) (m : machine) : bool :=
  match l with [] => true | k :: rest => Nat.ltb k (length (enabled m)) && walk_ok rest (pick m k) end.

Lemma reached_walk l : forall m, walk_ok l m = true -> reached m -> reached (fold_left pick l m).
Proof.
  induction l as [| k l IH]; intros m W R; [exact R |]. simpl in W. apply andb_true_iff in W as [Lk W].
  apply IH; [exact W |]. destruct R as (bs & gv & an & R). exists bs, gv, an.
  assert (E : In (pick m k) (enabled m)) by (apply nth_In; apply Nat.ltb_lt; exact Lk).
  clear W Lk IH. induction R as [m0 | m0 m1 m2 E0 R IHR].
  - eapply reaches_step; [eassumption | apply reaches_here].
  - eapply reaches_step; [eassumption | apply IHR; assumption].
Qed.

Definition opening := conductor [0] [] [].
Definition walk := repeat 0 18 ++ [1].
Definition before := fold_left pick walk opening.

Lemma reached_before : reached before.
Proof. apply reached_walk; [vm_compute; reflexivity | exists [0], [], []; apply reaches_here]. Qed.

Definition no_task := Task (Ret (Ok 0)) [] [] [] [] [] [] 0.
Definition task_at (m : machine) i := match nth_error (tasks m) i with Some t => t | None => no_task end.
Definition after (m : machine) i := match step_task m i (task_at m i) with Some m' => m' | None => m end.

(* The ask for at least {A} passes; the body in the trial tells {B}. *)
Definition read := after before 0.
Definition told := after before 1.

Lemma two_steps :
  nth_error (tasks before) 0 = Some (task_at before 0) /\ nth_error (tasks before) 1 = Some (task_at before 1) /\
  step_task before 0 (task_at before 0) = Some read /\ step_task before 1 (task_at before 1) = Some told.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ------------------------------------------------------------ they do not meet *)

(* Some task asks for at least {A}. Alike machines agree on it. *)
Definition asks_for_a (m : machine) :=
  existsb (fun t => match prog_of t with Ask (AtLeast _ v) _ => Nat.eqb v 1 | _ => false end) (tasks m).

Lemma alike_asks m m' : alike m m' -> asks_for_a m = asks_for_a m'.
Proof. intros [T _]. unfold asks_for_a. apply existsb_perm. apply up_to_eq. assumption. Qed.

Lemma after_one m b : forallb (fun x => Bool.eqb (asks_for_a x) b) (m :: enabled m) = true ->
  forall m', at_most_one improve final cells_of rule declare m m' -> asks_for_a m' = b.
Proof.
  intros H m' [-> | Hin]; rewrite forallb_forall in H;
    [specialize (H m (or_introl eq_refl)) | specialize (H m' (or_intror Hin))]; apply Bool.eqb_prop in H; assumption.
Qed.

(* After the tell, the ask for {A} is blocked and stays, whatever one step
   follows; after the ask, none asks it, whatever one step follows. *)
Theorem no_meet : ~ meet improve final cells_of rule declare read told.
Proof.
  intros (m3 & m4 & H3 & H4 & A).
  pose proof (after_one read false ltac:(vm_compute; reflexivity) m3 H3) as P3.
  pose proof (after_one told true ltac:(vm_compute; reflexivity) m4 H4) as P4.
  rewrite (alike_asks m3 m4 A) in P3. congruence.
Qed.

Theorem diamond_tasks_false :
  ~ (forall m i t j u m1 m2,
       reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
       step_task m i t = Some m1 -> step_task m j u = Some m2 -> meet improve final cells_of rule declare m1 m2).
Proof.
  intro H. destruct two_steps as (H0 & H1 & S0 & S1). apply no_meet.
  apply (H before 0 (task_at before 0) 1 (task_at before 1)); try assumption; [apply reached_before | discriminate].
Qed.

Theorem diamond_tasks_inconsistent : False.
Proof. apply diamond_tasks_false. exact (diamond_tasks improve final cells_of rule declare laws kept). Qed.
