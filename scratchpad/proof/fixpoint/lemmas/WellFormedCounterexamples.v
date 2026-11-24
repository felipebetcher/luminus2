(* `wf_steps` is false as stated, for every language: `well_formed` is
   not kept by a step from every state it holds of, only from those a run
   reaches. Two tasks of one group stand at the points [2;1] and [4;1] of
   one line; their names differ, so the state is well formed. The first
   makes a hole and goes on to the next point of its line, [4;1], the
   name the second holds. *)
From Stdlib Require Import List.
From Proof Require Import Engine EngineStatements fixpoint.Information.
Import ListNotations.

Section NotKept.
Variable L : language.

Definition flat_group (g : list nat) (k : kind) : group := Group g [] k None [] [] [] [] None [] [] [] [] [].
Definition at_point (p : prog) (n : list nat) : task := Task p [] [] [1] n (Block 0) (Own (Block 0)) [].
Definition maker : task := at_point (MakeHole 0 (fun _ => Ret (Ok (Value 0)))) [2; 1].
Definition ahead : task := at_point (Ret (Ok (Value 0))) [4; 1].
Definition two_on_a_line : state :=
  State [maker; ahead] [flat_group [1] Frame; flat_group [] Root] [] [] [] [] [] None Running.
Definition made_one : state :=
  step_ends L (replace (made_in two_on_a_line [1] (Described (Block 0) (Opened 0))) 0
                       [goes_on maker (Ret (Ok (Value 0)))]).

Lemma two_on_a_line_wf : wf L two_on_a_line.
Proof. vm_compute. reflexivity. Qed.

Lemma made_one_step : step L two_on_a_line made_one.
Proof.
  unfold step, steps. replace (fault_now L two_on_a_line) with (@None fault) by (vm_compute; reflexivity).
  cbv [faulted two_on_a_line]. apply in_map, in_or_app. left. vm_compute. left. reflexivity.
Qed.

Lemma made_one_not_wf : ~ wf L made_one.
Proof. unfold wf. vm_compute. discriminate. Qed.

Theorem wf_steps_fails : laws L -> ~ wf_steps L.
Proof.
  intros Hl H. apply made_one_not_wf.
  exact (H two_on_a_line made_one Hl two_on_a_line_wf made_one_step).
Qed.
End NotKept.
