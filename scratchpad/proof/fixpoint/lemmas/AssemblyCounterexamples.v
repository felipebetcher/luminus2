(* Two statements of the assembly are false as stated, for languages that
   keep their laws wherever one does: each keeps [L]'s values, holes,
   heads and equation, so its laws are [L]'s, joins facts by the larger
   word, and sets its own rules (`with_rules`).

   - `propagation_ends_alike`. `alike` reads where a fact came from
     (`told_by`, as a set), but a tell that does not raise a fact's value
     leaves the layer as it is, and the sources of the teller with it
     (`told_in`). Two actions tell [Fact 0] the value 7 from two places:
     whichever tells first is the fact's source at rest. The two runs end
     at rest, fault free, with no head in any class, and are not alike.
     So at that start `alike_from_the_fixed_point` and the three parts of
     the fixed point cannot all hold: the fixed point reads a fact by its
     value alone (`covered`), `alike` by its sources too.
   - `start_kept` and `completeness`, at a reached, well-formed state at
     rest. A fact told inside a round is in the round's layer, and so an
     item of the state, but `held` leaves out the layers of a round for a
     fact made outside it, even read from inside the round. The item is
     not covered by the state that holds it: the empty run from there
     keeps it nowhere. The round's own read of the fact waits for ever. *)
From Stdlib Require Import List Arith Lia Relations Permutation Setoid.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.Assembly fixpoint.lemmas.Assembly.
Import ListNotations.

Lemma Forall2_In_left_ex {A B} (R : A -> B -> Prop) l1 l2 x :
  Forall2 R l1 l2 -> In x l1 -> exists y, In y l2 /\ R x y.
Proof.
  intros F; induction F as [|a b l1 l2 Hab _ IH]; intros H; [destruct H|].
  destruct H as [<-|H]; [exists b; split; [now left|exact Hab]|].
  destruct (IH H) as (y & Hy & Ry). exists y. split; [now right|exact Ry].
Qed.

Definition larger (a b : value) : value := match a, b with Value x, Value y => Value (Nat.max x y) end.

(* [L] with facts joined by the larger word, owned by [Block 1], none read
   whole or final, every action of stage 0, and the rules given. *)
Definition with_rules (L : language) (rule : question -> prog) (assumed : question -> option value)
    (perform : action -> prog) (place : action -> option place) : language :=
  Language (shape_of L) (rebuild L) (of_hole L)
           (fun _ a b => Some (larger a b)) (fun _ _ => false) (fun _ => None) (fun _ => Block 1)
           rule (answer_join L) assumed (fun _ => Question 0) perform (fun _ => 0) place (fun _ => false)
           (equation L) (value_before L) (action_before L).

Section Laws.
Variables (L : language) (rule : question -> prog) (assumed : question -> option value)
          (perform : action -> prog) (place : action -> option place).
Local Abbreviation M := (with_rules L rule assumed perform place).

Lemma runs_alike n s g b p told made : run_in M n s g b p told made = run_in L n s g b p told made.
Proof.
  revert p told made. induction n as [|n IH]; intros p told made; [reflexivity|].
  destruct p as [[]| | | | | x k | | | | | | | | | |]; cbn [run_in]; try reflexivity; apply IH.
Qed.

Lemma equation_runs_alike s g a b : equation_run M s g a b = equation_run L s g a b.
Proof. apply runs_alike. Qed.

Lemma with_rules_laws : laws L -> laws M.
Proof.
  intros [(H1 & H2 & H3 & H4 & _ & _ & _ & _ & _ & Ha & Hv & Hc) He]. split.
  - refine (conj H1 (conj H2 (conj H3 (conj H4 (conj _ (conj _ (conj _ (conj _ (conj _ (conj Ha (conj Hv Hc))))))))))).
    + intros f [a]; cbn. now rewrite Nat.max_id.
    + intros f [a] [b]; cbn. now rewrite Nat.max_comm.
    + intros f [a] [b] [c]; cbn. now rewrite Nat.max_assoc.
    + intros f v w u E; discriminate.
    + intros f z E; discriminate.
  - unfold equation_law. setoid_rewrite equation_runs_alike. exact He.
Qed.
End Laws.

(* ------------------------------------------------------------ walks *)

Section Walks.
Variable M : language.

Definition pick (s : state) (k : nat) : state := nth k (map (step_ends M) (propagation_steps M s)) s.

(* The steps [ks] from [s], each taken where nothing has faulted. *)
Fixpoint walk_ok (s : state) (ks : list nat) : bool :=
  match ks with
  | [] => true
  | k :: rest => match faulted s, fault_now M s with
                 | None, None => Nat.ltb k (length (propagation_steps M s)) && walk_ok (pick s k) rest
                 | _, _ => false
                 end
  end.

Lemma walk_ok_propagates s ks : walk_ok s ks = true -> propagates M s (fold_left pick ks s).
Proof.
  revert s; induction ks as [|k ks IH]; intros s H; [apply rt_refl|].
  cbn [walk_ok] in H. destruct (faulted s) eqn:F; [discriminate|]. destruct (fault_now M s) eqn:N; [discriminate|].
  apply andb_prop in H. destruct H as [Hk H]. apply Nat.ltb_lt in Hk.
  apply rt_trans with (pick s k); [apply rt_step|now apply IH].
  split; [split; assumption|]. apply nth_In. now rewrite length_map.
Qed.

Lemma at_rest_alone s : propagation_steps M s = [] -> forall s', ~ propagation_step M s s'.
Proof. intros E s' [_ H]. rewrite E in H. exact H. Qed.

Lemma propagates_runs s s' : propagates M s s' -> runs M s s'.
Proof.
  intros H; induction H as [a b Hab|a|a b c _ IH1 _ IH2];
    [apply rt_step, propagation_is_step, Hab|apply rt_refl|eapply rt_trans; eassumption].
Qed.
End Walks.

(* ------------------------------------------------------------ two tellers *)

Definition two_tellers (L : language) : language :=
  with_rules L (fun _ => Attempt (Post (Action 1) (Post (Action 2) (Ret (Ok (Value 0))))) (fun r => Ret r))
             (fun _ => None) (fun _ => TellFact (Fact 0) (Value 7) (Ret (Ok (Value 0))))
             (fun a => match a with Action n => Some (Place n 0 0) end).

Section TwoTellers.
Variable L : language.
Local Abbreviation M := (two_tellers L).

Definition tellers_start := start M Running [Block 1] [].
(* The question asked, the body tried, the two actions posted; then the
   action of place 2 tells first, or the one of place 1; then every task
   runs to its end. *)
Definition first_two := fold_left (pick M) [0; 0; 0; 0; 1; 0; 0; 0; 0] tellers_start.
Definition first_one := fold_left (pick M) [0; 0; 0; 0; 2; 0; 0; 0; 0] tellers_start.

(* What the try, [[2;0;1]], holds of [Fact 0] at rest. *)
Definition told_there (s : state) :=
  option_map (fun h => assoc fact_eqb (facts h) (Fact 0)) (find (fun h => same_path (gid h) [2; 0; 1]) (groups s)).
Definition from (n : nat) := Told (Value 7) [FromRun (Some (Place n 0 0))].

Lemma no_equations_no_heads s :
  laws L -> Forall (fun h => equations h = []) (groups s) -> one_head_each M s.
Proof.
  intros [(H1 & _) _] Hall g x.
  assert (E : store_at s g = []).
  { unfold store_at. induction (chain s g) as [|h l IH]; [reflexivity|]. cbn. rewrite IH, app_nil_r.
    unfold layer_equations. destruct (find_group s h) as [k|] eqn:F; [|reflexivity].
    apply find_some in F. apply (proj1 (Forall_forall _ _) Hall), F. }
  unfold heads_of, class_values, class_of. rewrite E. cbn. rewrite H1. cbn. auto.
Qed.

(* Both runs rest, fault free, with no head in any class. *)
Lemma both_rest : laws L ->
  propagates M tellers_start first_two /\ (forall s', ~ propagation_step M first_two s') /\ fault_free M first_two /\ one_head_each M first_two /\
  propagates M tellers_start first_one /\ (forall s', ~ propagation_step M first_one s') /\ fault_free M first_one /\ one_head_each M first_one.
Proof.
  intros Hl. repeat split.
  all: first [ apply (walk_ok_propagates M); vm_compute; reflexivity
             | apply (at_rest_alone M); vm_compute; reflexivity
             | vm_compute; reflexivity
             | apply (no_equations_no_heads _ Hl); vm_compute; repeat constructor ].
Qed.

(* The try holds the fact from place 2 in one, from place 1 in the other. *)
Lemma ends_apart : ~ alike first_two first_one.
Proof.
  intros A. destruct A as (_ & (gs & P & F) & _).
  assert (T2 : told_there first_two = Some (Some (from 2))) by (vm_compute; reflexivity).
  unfold told_there in T2. destruct (find _ (groups first_two)) as [h|] eqn:Fh; [|discriminate].
  injection T2 as T2. apply find_some in Fh. destruct Fh as [Hh Gh].
  destruct (Forall2_In_left_ex _ _ _ _ F Hh) as (k & Hk & (Gk & _ & _ & _ & Fk & _)).
  apply (Permutation_in _ (Permutation_sym P)) in Hk.
  assert (O : Forall (fun k => same_path (gid k) [2; 0; 1] = true -> assoc fact_eqb (facts k) (Fact 0) = Some (from 1))
                     (groups first_one)).
  { vm_compute. repeat constructor; intros E; first [discriminate E | reflexivity]. }
  rewrite Forall_forall in O. specialize (O k Hk). rewrite <- Gk in O. specialize (O Gh).
  specialize (Fk (Fact 0)). rewrite T2, O in Fk. destruct Fk as (_ & I & _).
  destruct (I (FromRun (Some (Place 2 0 0))) (or_introl eq_refl)) as [E|[]]. discriminate E.
Qed.

Theorem propagation_ends_alike_fails : laws L -> ~ propagation_ends_alike M.
Proof.
  intros Hl Hends. apply ends_apart.
  destruct (both_rest Hl) as (P2 & R2 & F2 & O2 & P1 & R1 & F1 & O1).
  apply (Hends tellers_start first_two first_one (with_rules_laws L _ _ _ _ Hl)); try assumption.
  - exists Running, [Block 1], []. apply rt_refl.
  - reflexivity.
Qed.

Theorem alike_from_the_fixed_point_fails_here :
  laws L -> alike_from_the_fixed_point M -> ~ (soundness M tellers_start /\ completeness M tellers_start /\ rest_is_frontier M tellers_start).
Proof.
  intros Hl Halike (So & Co & Fr). apply ends_apart.
  destruct (both_rest Hl) as (P2 & R2 & F2 & O2 & P1 & R1 & F1 & O1).
  destruct (path_of_propagates M tellers_start first_two P2) as [H2 Path2].
  destruct (path_of_propagates M tellers_start first_one P1) as [H1 Path1].
  apply (Halike tellers_start So Co Fr H2 first_two H1 first_one (with_rules_laws L _ _ _ _ Hl) eq_refl); try assumption.
  - vm_compute. reflexivity.
  - now apply at_rest_of_no_step.
  - now apply at_rest_of_no_step.
Qed.
End TwoTellers.

(* ------------------------------------------------------------ a fact told in a round *)

Definition round_teller (L : language) : language :=
  with_rules L (fun q => match q with
                         | Question 0 => Attempt (Ask (Question 1) (fun r => Ret r)) (fun r => Ret r)
                         | _ => TellFact (Fact 0) (Value 7) (AtLeast (Fact 0) (Value 7) (Ret (Ok (Value 0)))) end)
               (fun q => match q with Question 1 => Some (Value 3) | _ => None end)
               (fun _ => Ret (Ok (Value 0))) (fun _ => None).

Section RoundTeller.
Variable L : language.
Local Abbreviation M := (round_teller L).

(* The block's question tries a body that asks [Question 1], which assumes
   something of itself and so runs in a round, [[0;0;2;0;1]]; the round's
   rule tells [Fact 0] the value 7, then waits to read it. *)
Definition round_start := start M Running [Block 1] [].
Definition round_rest := fold_left (pick M) [0; 0; 0; 0] round_start.
Definition round_fact := IFact [0; 0; 2; 0; 1] (Fact 0) (Told (Value 7) [FromRun None]).

Lemma round_rest_reached : reached M round_rest.
Proof. exists Running, [Block 1], []. apply propagates_runs, walk_ok_propagates. vm_compute. reflexivity. Qed.

Lemma round_rest_wf : wf M round_rest.
Proof. vm_compute. reflexivity. Qed.

Lemma round_rest_at_rest : at_rest M round_rest /\ fault_free M round_rest.
Proof.
  assert (F : fault_free M round_rest) by (vm_compute; split; reflexivity).
  split; [|exact F]. apply (at_rest_of_no_step M _ F), at_rest_alone. vm_compute. reflexivity.
Qed.

Lemma round_fact_held : In round_fact (items_of round_rest).
Proof. vm_compute. tauto. Qed.

Lemma round_fact_uncovered : ~ covered M round_rest round_fact.
Proof.
  intros [(g & G & F)|(w & W & _)].
  - injection G as <-. vm_compute in F. discriminate F.
  - vm_compute in W. discriminate W.
Qed.

Theorem start_kept_fails : laws L -> ~ start_kept M round_rest.
Proof.
  intros Hl H. apply round_fact_uncovered.
  apply (H [] round_rest (with_rules_laws L _ _ _ _ Hl) eq_refl round_rest_wf (path_here M round_rest) eq_refl
           round_fact round_fact_held).
  intros t E; discriminate E.
Qed.

Theorem completeness_fails : laws L -> ~ completeness M round_rest.
Proof.
  intros Hl H. destruct round_rest_at_rest as [R F].
  destruct (H [] round_rest (with_rules_laws L _ _ _ _ Hl) eq_refl round_rest_wf (path_here M round_rest) R F
              round_fact (from_start M round_rest round_fact round_fact_held)) as [C|[]].
  exact (round_fact_uncovered C).
Qed.
End RoundTeller.
