(* `grows_attempt` and `grows_tell_fact` are false for every language that
   keeps its laws, on the falling layer of `ends_grow_fails_on_a_falling_layer`
   (fixpoint/lemmas/FoundationsCounterexamples.v): Root keeps an older entry
   of a fact that is not below its first, so `held` reads the first alone
   and the older entry, an item of the state, is covered neither before the
   step nor after it. An attempt opens a group beside it; a tell of the
   value Root holds first replaces its task alone. Neither fails a group,
   and `step_ends` leaves both as they are. *)
From Stdlib Require Import List Bool PeanoNat.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.lemmas.FoundationsCounterexamples
  fixpoint.Attempt fixpoint.TellFact.
Import ListNotations.

Section Falling.
Variable L : language.
Hypothesis Hl : laws L.

(* Root falling, and one task in it. *)
Definition falling_with (a b : value) (t : task) := State [t] [falling_root a b] [] [] [] [] [] None Running.

Definition attempt_at_root := Task (Attempt (Ret (Ok (Value 0))) (fun r => Ret r)) [] [] [] [0] (Block 0) (Own (Block 0)) [].

Lemma not_covered_where_it_falls s a b : held L s [] fact_zero = Some (Told a []) -> failed_at s [] = false ->
  join L fact_zero b a <> Some a -> ~ covered L s (IFact [] fact_zero (Told b [])).
Proof.
  intros Hh Hf N [[g [Hg Hg']]|[w [Hw J]]].
  - cbn in Hg; injection Hg as <-. congruence.
  - rewrite Hh in Hw. injection Hw as <-. exact (N J).
Qed.

Theorem grows_attempt_fails : ~ grows_attempt L.
Proof.
  intros H. destruct (one_falls L Hl) as (a & b & N).
  set (s := falling_with a b attempt_at_root).
  set (s' := attempted L s 0 attempt_at_root (Ret (Ok (Value 0))) (fun r => Ret r)).
  assert (Hs : step_task L s 0 attempt_at_root = Some s') by (vm_compute; reflexivity).
  assert (He : step_ends L s' = s') by (vm_compute; reflexivity).
  apply (not_covered_where_it_falls (step_ends L s') a b); [rewrite He; vm_compute; reflexivity|rewrite He; vm_compute; reflexivity|exact N|].
  apply (H s 0 attempt_at_root s' Hl eq_refl ltac:(vm_compute; reflexivity) eq_refl
           ltac:(now exists (Ret (Ok (Value 0))), (fun r => Ret r)) Hs ltac:(rewrite He; reflexivity)).
  - cbn; tauto.
  - discriminate.
Qed.

(* A tell by the fact's own block, outside any try, of the value Root
   holds first: it reads the value there and replaces its task. *)
Definition tell_at_root (a : value) := Task (TellFact fact_zero a (Ret (Ok (Value 0)))) [] [] [] [0] (owner L fact_zero) (Own (owner L fact_zero)) [].

Theorem grows_tell_fact_fails : ~ grows_tell_fact L.
Proof.
  intros H. destruct (one_falls L Hl) as (a & b & N).
  pose proof Hl as ((_ & _ & _ & _ & Hidem & _) & _).
  set (s := falling_with a b (tell_at_root a)).
  set (s' := replace s 0 [stays (tell_at_root a) (Ret (Ok (Value 0)))]).
  assert (Hs : step_task L s 0 (tell_at_root a) = Some s').
  { unfold step_task. cbn - [takes_tell held]. unfold takes_tell. cbn - [held].
    destruct (whole L fact_zero); cbn - [held];
      (destruct (owner L fact_zero) as [w]; cbn - [held]; rewrite Nat.eqb_refl; cbn;
       rewrite Hidem; destruct a as [n]; cbn; rewrite Nat.eqb_refl; reflexivity). }
  assert (He : step_ends L s' = s') by (vm_compute; reflexivity).
  apply (not_covered_where_it_falls (step_ends L s') a b); [rewrite He; vm_compute; reflexivity|rewrite He; vm_compute; reflexivity|exact N|].
  apply (H s 0 (tell_at_root a) s' Hl eq_refl ltac:(vm_compute; reflexivity) eq_refl
           ltac:(now exists fact_zero, a, (Ret (Ok (Value 0)))) Hs ltac:(rewrite He; reflexivity)).
  - cbn; tauto.
  - discriminate.
Qed.
End Falling.
