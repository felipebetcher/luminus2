(* Early cutoff where an inner question has effects (Model.v).

   An inner question may tell facts and make cells. What the asker goes on
   from is the inner answer and the state after it; so for cutoff the
   output of an inner question is its answer with what it told and the
   cells it made.

   - `answer_and_change_suffice`: two states the readings cannot tell
     apart, an inner question asked in each that gives the same answer,
     tells the same and makes as many cells: the asker goes on alike from
     both (`readings_decide`).
   - `answer_alone_is_not_enough`: an inner question that gives the same
     answer in two scopes, and tells a fact in one only: the asker, reading
     that fact, goes on differently.
   Inside a cycle, a question that reads the head's assumption saw, in
   the last round, the head's final answer (`cycle_answer_is_least`: the
   last round starts from the answer and changes nothing). So its record
   is its own reads with the head and that answer: the record with cutoff,
   the head being the inner question. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Model Coverage Exact.
Import ListNotations.

Lemma find_front {A} (w l m : list (nat * A)) f : find l f = find m f -> find (w ++ l) f = find (w ++ m) f.
Proof.
  induction w as [|[g v] w IH]; simpl; auto. intros E. destruct (Nat.eqb f g); auto.
Qed.

Theorem answer_and_change_suffice join rule s t q r s1 t1 w n k r2 s2 :
  alike s t ->
  asked join rule s (Ruled q) r s1 -> asked join rule t (Ruled q) r t1 ->
  facts s1 = w ++ facts s -> facts t1 = w ++ facts t ->
  cells s1 = cells s + n -> cells t1 = cells t + n ->
  run join rule s1 (k r) r2 s2 -> exists t2, run join rule t1 (k r) r2 t2 /\ alike s2 t2.
Proof.
  intros A H1 H2 F1 F2 C1 C2 R.
  apply (readings_decide join rule s1 (k r) r2 s2 R).
  pose proof (asked_frame _ _ _ _ _ _ H1) as G1. pose proof (asked_frame _ _ _ _ _ _ H2) as G2.
  unfold frame in G1, G2. inversion G1 as [[S1 X1 O1]]. inversion G2 as [[S2 X2 O2]].
  destruct A as [Ff [Fc [Fs [Fx Fo]]]].
  split; [|split; [|split; [|split]]].
  - intros f. rewrite F1, F2. apply find_front. auto.
  - lia.
  - congruence.
  - intros c. unfold inforce. rewrite X1, X2. apply Fx.
  - intros x. rewrite O1, O2. apply Fo.
Qed.

(* The inner question reads the type of variable 0; where it is 1 it tells
   fact 0, and in both scopes it answers 0. *)
Definition tells_where_one : nat -> prog :=
  fun _ => Ask (TypeAt 0) (fun r => match r with Ok 1 => Tell 0 1 (fun _ => Ret (Ok 0)) | _ => Ret (Ok 0) end).

Definition asks_then_reads : prog := Ask (Ruled 0) (fun _ => Ask (Fact 0) Ret).

Theorem answer_alone_is_not_enough :
  let s := State [] 0 [Binding 1 None None] [] [] in
  let t := State [] 0 [Binding 2 None None] [] [] in
  run (fun _ _ => None) tells_where_one s asks_then_reads (Ok 1) (State [(0, 1)] 0 [Binding 1 None None] [] []) /\
  run (fun _ _ => None) tells_where_one t asks_then_reads (Waits 0) t.
Proof.
  split.
  - eapply run_ask.
    + replace (State [(0, 1)] 0 [Binding 1 None None] [] []) with
        (settle (State [] 0 [Binding 1 None None] [] []) (closed (State [] 0 [Binding 1 None None] [] [])
          (State [(0, 1)] 0 [Binding 1 None None] [] [0])) (Ok 0)) by reflexivity.
      apply asked_ruled; [simpl; tauto |].
      eapply run_ask; [apply asked_here; reflexivity |]. simpl.
      eapply run_tell; [reflexivity | constructor].
    + eapply run_ask; [apply asked_here; reflexivity | constructor].
  - eapply run_ask.
    + replace (State [] 0 [Binding 2 None None] [] []) with
        (settle (State [] 0 [Binding 2 None None] [] []) (closed (State [] 0 [Binding 2 None None] [] [])
          (opened 0 (State [] 0 [Binding 2 None None] [] []))) (Ok 0)) at 2 by reflexivity.
      apply asked_ruled; [simpl; tauto |].
      eapply run_ask; [apply asked_here; reflexivity | constructor].
    + eapply run_ask; [apply asked_here; reflexivity | constructor].
Qed.
