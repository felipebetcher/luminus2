(* The diamond for every rule, `diamond_tasks` (Diamond.v), is false.

   A read joins the layers from Root in, and where a join refuses it
   keeps the inner value (`held_in`, Machine.v). A round's tells are
   judged only against the round, so a round may hold a value its frame
   refuses. A tell in the frame can then lower what a read in the round
   sees: before the tell the read sees the join of the two layers; after
   it, only the round's value. A step a task in the round could take
   before is then blocked, and the two steps do not meet.

   The machine below is reached from a conductor in seven steps. Values
   of the one fact are sets of three bits, the first two of which
   conflict (`improve`). The block's rule opens its try, tells the
   block's fact {C}, checks question 2 (stage 0, so a task beside it)
   and asks question 1, which assumes something of itself, so its rule
   runs in a round. That rule tells {A} in the round. Then:
   - the round's rule asks for at least {A, C}: the read joins {C} from
     the try and {A} from the round, so it passes;
   - question 2's rule tells {B, C} in the try, judged against the try
     and Root only: it fits.
   After that tell the try holds {B, C}, which refuses {A}, so the read in
   the round sees {A} alone and the ask is blocked. One side has a task
   asking for at least {A, C} after any step or none; the other has none.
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
   in a round; 2: a question checked beside it. *)
Definition rule (q : nat) : prog :=
  match q with
  | 0 => Attempt (Tell fact_told 4 (Check 2 [] 0 (Ask (Ruled 1 []) (fun _ => Ret (Ok 0))))) (fun _ => Ret (Ok 0))
  | 1 => Tell fact_told 1 (Ask (AtLeast fact_told 5) (fun _ => Ask (AtLeast (Owned block_key 1) 1) (fun _ => Ret (Ok 0))))
  | _ => Tell fact_told 6 (Ret (Ok 0))
  end.
Definition declare (q : nat) : declared :=
  Declared One (fun a b => Some (Nat.max a b)) (fun _ => true) (match q with 1 => Some 0 | _ => None end) 0.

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

(* The step of the task at position [i], or nothing. *)
Definition taken (m : machine) (i : nat) : machine :=
  match nth_error (tasks m) i with
  | Some t => match step_task m i t with Some m' => m' | None => m end
  | None => m end.

Definition opening := conductor [0] [] [].
(* Into the rule, open the try, tell {C}, check, ask the round, tell {A}
   in the round, and question 2's rule entered. *)
Definition before := fold_left taken [0; 0; 0; 0; 0; 0; 1] opening.
(* Question 2's rule tells {B, C} in the try. *)
Definition told := taken before 0.
(* The round's rule passes its ask for at least {A, C}. *)
Definition read := taken before 1.

Lemma reached_taken m i : reached m -> taken m i <> m -> reached (taken m i).
Proof.
  intros (bs & gv & an & R) Ne. exists bs, gv, an.
  assert (E : In (taken m i) (enabled m)).
  { revert Ne. unfold taken. destruct (nth_error (tasks m) i) as [t |] eqn:Et; [| tauto].
    destruct (step_task m i t) as [m' |] eqn:S; [| tauto]. intros _. eapply enabled_task; eassumption. }
  clear Ne. induction R as [m0 | m0 m1 m2 E0 R IH].
  - eapply reaches_step; [eassumption | apply reaches_here].
  - eapply reaches_step; [eassumption | apply IH; assumption].
Qed.

Lemma reached_before : reached before.
Proof.
  unfold before. simpl fold_left.
  repeat (apply reached_taken; [| vm_compute; discriminate]).
  exists [0], [], []. apply reaches_here.
Qed.

Definition no_task := Task (Ret (Ok 0)) [] [] [] [] [] [] 0.
Definition task_at (m : machine) i := match nth_error (tasks m) i with Some t => t | None => no_task end.

Lemma two_steps :
  nth_error (tasks before) 0 = Some (task_at before 0) /\ nth_error (tasks before) 1 = Some (task_at before 1) /\
  step_task before 0 (task_at before 0) = Some told /\ step_task before 1 (task_at before 1) = Some read.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ------------------------------------------------------------ they do not meet *)

(* Some task asks for at least {A, C}. Alike machines agree on it. *)
Definition asks_for_five (m : machine) :=
  existsb (fun t => match prog_of t with Ask (AtLeast _ v) _ => Nat.eqb v 5 | _ => false end) (tasks m).

Lemma alike_asks m m' : alike m m' -> asks_for_five m = asks_for_five m'.
Proof. intros [T _]. unfold asks_for_five. apply existsb_perm. apply up_to_eq. assumption. Qed.

Lemma after_one m b : forallb (fun x => Bool.eqb (asks_for_five x) b) (m :: enabled m) = true ->
  forall m', at_most_one improve final cells_of rule declare m m' -> asks_for_five m' = b.
Proof.
  intros H m' [-> | Hin]; rewrite forallb_forall in H;
    [specialize (H m (or_introl eq_refl)) | specialize (H m' (or_intror Hin))]; apply Bool.eqb_prop in H; assumption.
Qed.

(* After the tell, the ask for {A, C} is blocked and stays, whatever one
   step follows; after the ask, none asks it, whatever one step follows. *)
Theorem no_meet : ~ meet improve final cells_of rule declare told read.
Proof.
  intros (m3 & m4 & H3 & H4 & A).
  pose proof (after_one told true ltac:(vm_compute; reflexivity) m3 H3) as P3.
  pose proof (after_one read false ltac:(vm_compute; reflexivity) m4 H4) as P4.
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
