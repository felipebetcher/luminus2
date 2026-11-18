(* What on disk is trusted.

   A record taken gives its answer in place of a run. Judging it checks
   its looks, never its answer: a record whose answer is wrong is taken
   where its looks hold. So a store on disk is inside what is trusted,
   for what it says, unless something checks it.

   - `a_wrong_answer_is_taken`: a record whose looks hold and whose
     answer is not the rule's is taken, and gives that answer.
   - `version_as_a_look`: a record that looked at the version of the
     rules it was found under is not taken under another version. It is
     sound where one version means one set of rules; where two sets of
     rules share a version, a record of one is taken under the other and
     gives an answer the other's rules do not (`stale_version_is_unsound`).

   Each defence, and what it keeps:
   - the version of the language and of each feature's rules, as a look:
     keeps "an answer given again is the one computed" across versions,
     assuming a version changes whenever the rules do (made true by
     deriving it from a print of the rules' code, which is again a hash,
     or by people, who forget);
   - a print of the record itself: tells a damaged record from a sound
     one, with the probability the hash gives (`sound_iff_exact`,
     Fingerprint.v, with the record as the value); nothing against a
     forger, who prints what he writes, unless the print is keyed with a
     secret the forger lacks, which is assumed;
   - the kernel run again on what a record gives: keeps by proof that no
     block is admitted that the kernel's rules refuse
     (`untold_stays_untold`, boundary/Leaving.v), at the cost of the
     kernel following the way, not searching.
   What is simply assumed: that the hash used for prints is exact on
   what is compared, and that whoever writes the store with a secret key
   keeps it. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Records.
Import ListNotations.

Arguments Look {item value}.
Arguments Give {item value}.
Arguments answer {item value}.
Arguments looks {item value}.
Arguments agrees {item value}.

(* A record: what was looked at, and the answer. *)
Record kept (item : Type) := Kept { seen : list (item * nat); given : nat }.
Arguments seen {item}.
Arguments given {item}.

(* Taken where its looks hold: its answer, in place of the rule's. *)
Definition taken {item} (k : kept item) (t : item -> nat) : option nat :=
  if agrees_dec item nat Nat.eq_dec (seen k) t then Some (given k) else None.

Theorem a_wrong_answer_is_taken {item} (r : rule item nat) s :
  let wrong := Kept item (looks r s) (S (answer r s)) in
  taken wrong s = Some (S (answer r s)) /\ answer r s <> S (answer r s).
Proof.
  intros wrong. unfold taken. simpl.
  destruct (agrees_dec item nat Nat.eq_dec (looks r s) s) as [_|n]; [split; [auto | lia] |].
  exfalso. apply n. apply looks_agree.
Qed.

(* Items: the version of the rules (0), and a fact (1). Under version v
   the rule is `rules v`. *)
Definition version_item := 0.
Definition rules (v : nat) : rule nat nat :=
  Look version_item (fun _ => Look 1 (fun x => Give (if Nat.eqb v 1 then x else x + 1))).

Definition under (v x : nat) : nat -> nat := fun i => if Nat.eqb i version_item then v else x.

Theorem version_as_a_look :
  taken (Kept nat (looks (rules 1) (under 1 5)) (answer (rules 1) (under 1 5))) (under 2 5) = None /\
  taken (Kept nat (looks (rules 1) (under 1 5)) (answer (rules 1) (under 1 5))) (under 1 5) = Some (answer (rules 1) (under 1 5)).
Proof. split; reflexivity. Qed.

(* Two sets of rules under one version: a record of the first is taken
   under the second and gives what the second does not. *)
Definition stale_rules : rule nat nat := Look version_item (fun _ => Look 1 (fun x => Give (x + 1))).

Theorem stale_version_is_unsound :
  taken (Kept nat (looks (rules 1) (under 1 5)) (answer (rules 1) (under 1 5))) (under 1 5) = Some 5 /\
  answer stale_rules (under 1 5) = 6.
Proof. split; reflexivity. Qed.
