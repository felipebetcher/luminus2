(* Waiting: what a system must keep to wait in place of doing again.

   A small model of its own: facts that join, and checks that wait on a
   fact. A check is a black box: told the fact's answer, it says which
   facts to tell. Checking where the fact is told runs the check now;
   where it is not, the check is kept with the fact it waits on, and is
   run when the fact is told.

   - `waiting_is_in_place`: a check kept until its fact is told leaves
     what checking after the fact was told leaves.
   - `keeps_the_check`, `keeps_what_it_waits_on`, `keeps_that_it_waits`:
     two states that differ only in a waiting check's answers, only in the
     fact it waits on, or only in whether it still waits, are told apart
     by a later tell. So any system that waits in place keeps, for each
     waiting check, the check, the fact it waits on, and that it has not
     run (`waiting_is_forced`).
   - `woken_once_depends_on_order`: where the fact a check waits on may
     improve, a check run once, on the first answer, makes the store
     depend on the order the fact was told in. A check that reads a fact
     that improves must be run again as it improves, or the order of
     telling changes an answer. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.

Section Waiting.
Variable j : nat -> nat -> nat.

Definition check := nat -> list (nat * nat).

Record wstate := WState { facts : nat -> option nat; waiting : list (nat * check) }.

Definition set (s : nat -> option nat) (f v : nat) : nat -> option nat :=
  fun g => if Nat.eqb g f then Some (match s f with None => v | Some w => j w v end) else s g.

Fixpoint tell_all (s : nat -> option nat) (ws : list (nat * nat)) : nat -> option nat :=
  match ws with [] => s | (f, v) :: rest => tell_all (set s f v) rest end.

(* The checks that wait on f, and those that wait on something else. *)
Definition on (f : nat) (w : nat * check) := Nat.eqb (fst w) f.

(* Telling: the fact joins; where it was not told, every check waiting on
   it is run with its answer, in the order they were kept. *)
Definition tell (s : wstate) (f v : nat) : wstate :=
  match facts s f with
  | Some _ => WState (set (facts s) f v) (waiting s)
  | None =>
      let woken := filter (on f) (waiting s) in
      WState (fold_left (fun acc w => tell_all acc (snd w v)) woken (set (facts s) f v))
             (filter (fun w => negb (on f w)) (waiting s))
  end.

(* Checking: now where the fact is told, or kept. *)
Definition check_on (s : wstate) (f : nat) (c : check) : wstate :=
  match facts s f with
  | Some v => WState (tell_all (facts s) (c v)) (waiting s)
  | None => WState (facts s) ((f, c) :: waiting s)
  end.

Lemma set_new s f v : s f = None -> set s f v f = Some v.
Proof. intros e. unfold set. rewrite Nat.eqb_refl, e. auto. Qed.

(* A check kept until its fact is told leaves what checking after the
   fact was told leaves, where nothing else waits on the fact. *)
Theorem waiting_is_in_place s f v c :
  facts s f = None -> filter (on f) (waiting s) = [] ->
  tell (check_on s f c) f v = check_on (tell s f v) f c.
Proof.
  intros N E. unfold check_on. rewrite N. unfold tell. simpl. rewrite N, E. simpl.
  assert (O : on f (f, c) = true) by (unfold on; simpl; apply Nat.eqb_refl).
  rewrite O. simpl. rewrite set_new by auto. auto.
Qed.

(* What a later tell shows of a state: the answer of each fact after it. *)
Definition after (s : wstate) (f v : nat) (g : nat) := facts (tell s f v) g.

Definition only_waits (f : nat) (c : check) := WState (fun _ => None) [(f, c)].

(* The check is kept: two checks that tell differently are told apart. *)
Theorem keeps_the_check f v c c' g :
  tell_all (set (fun _ => None) f v) (c v) g <> tell_all (set (fun _ => None) f v) (c' v) g ->
  after (only_waits f c) f v g <> after (only_waits f c') f v g.
Proof. unfold after, tell, only_waits, on. simpl. rewrite Nat.eqb_refl. simpl. auto. Qed.

(* What it waits on is kept: a check waiting on f is run by telling f,
   one waiting on another fact is not. *)
Theorem keeps_what_it_waits_on f f' v :
  f <> f' -> f <> 100 ->
  after (only_waits f (fun _ => [(100, 1)])) f v 100 <> after (only_waits f' (fun _ => [(100, 1)])) f v 100.
Proof.
  intros n m. unfold after, tell, only_waits, on, set. simpl.
  rewrite Nat.eqb_refl. apply Nat.eqb_neq in n. rewrite Nat.eqb_sym in n. rewrite n. simpl.
  assert (M : Nat.eqb 100 f = false) by (apply Nat.eqb_neq; auto).
  change (match f with 100 => true | _ => false end) with (Nat.eqb 100 f). rewrite M.
  unfold set. rewrite Nat.eqb_refl, M. discriminate.
Qed.

(* That it still waits is kept: a check waiting, and the same store with
   the check gone, are told apart by telling its fact. *)
Theorem keeps_that_it_waits f v :
  f <> 100 ->
  after (only_waits f (fun _ => [(100, 1)])) f v 100 <> after (WState (fun _ => None) []) f v 100.
Proof.
  intros n. unfold after, tell, only_waits, on, set. simpl. rewrite Nat.eqb_refl. simpl.
  assert (M : Nat.eqb 100 f = false) by (apply Nat.eqb_neq; auto).
  change (match f with 100 => true | _ => false end) with (Nat.eqb 100 f). rewrite M.
  unfold set. rewrite Nat.eqb_refl, M. discriminate.
Qed.

End Waiting.

(* Any system that tells and checks as this model does, and is in one
   state after two histories, gives the same after every later tell; so
   two histories the model's later tells tell apart leave it in two
   states. *)
Section Forced.
Variable j : nat -> nat -> nat.
Variable inner : Type.
Variable tells : inner -> nat -> nat -> inner.
Variable reads : inner -> nat -> option nat.
Variable model_of : inner -> wstate -> Prop.
Hypothesis meets : forall a s f v, model_of a s -> model_of (tells a f v) (tell j s f v).
Hypothesis reads_meet : forall a s g, model_of a s -> reads a g = facts s g.

Theorem waiting_is_forced a s1 s2 f v g :
  model_of a s1 -> model_of a s2 -> facts (tell j s1 f v) g <> facts (tell j s2 f v) g -> False.
Proof.
  intros M1 M2 D. apply D.
  rewrite <- (reads_meet _ _ g (meets _ _ f v M1)), <- (reads_meet _ _ g (meets _ _ f v M2)). auto.
Qed.

End Forced.

(* -------------------------------------------- run once, and the order *)

(* The join keeps the larger answer; the check tells g the answer it was
   woken with. Told 1 then 2, and told 2 then 1, the fact is 2 both ways,
   but the check ran once, on the first, and g differs. *)
Theorem woken_once_depends_on_order :
  let s := only_waits 0 (fun v => [(1, v)]) in
  facts (tell Nat.max (tell Nat.max s 0 1) 0 2) 0 = facts (tell Nat.max (tell Nat.max s 0 2) 0 1) 0 /\
  facts (tell Nat.max (tell Nat.max s 0 1) 0 2) 1 <> facts (tell Nat.max (tell Nat.max s 0 2) 0 1) 1.
Proof. simpl. split; [reflexivity | discriminate]. Qed.
