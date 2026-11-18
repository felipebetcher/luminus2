(* Early cutoff where an inner question has effects, over the design. For cutoff, an inner question's output is its
   answer with what it told, the cells it made and the checks it kept. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore DSimulate DCoverage.
Import ListNotations.

Section Effects.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable rule : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.
Hypothesis rule_ext : forall g g' q, (forall f, g f = g' f) -> rule g q = rule g' q.

Lemma asked_frame s q o s1 :
  asked improve final rule declare s q o s1 -> scope s1 = scope s /\ forces s1 = forces s /\ open s1 = open s.
Proof.
  intros H. inversion H as [? ? ? ? e | ? ? ? ? n R | ? ? ? ? ? n R | ? ? ? ? n R | |]; subst.
  - destruct q; simpl in e; inversion e; subst; auto.
  - destruct (extent_rounds _ _ _ _ _ _ _ _ _ R) as [e1 [e2 _]].
    destruct (refused r); [rewrite (undo_closed_rounds _ _ _ _ _ _ _ _ _ R) |]; unfold closed, with_cells; simpl; auto.
  - rewrite (undo_closed_rounds _ _ _ _ _ _ _ _ _ R). auto.
  - rewrite (undo_closed_rounds _ _ _ _ _ _ _ _ _ R). unfold with_cells. simpl. auto.
  - auto.
  - auto.
Qed.

Lemma find_front (w l m : list (nat * nat)) f : find l f = find m f -> find (w ++ l) f = find (w ++ m) f.
Proof. induction w as [|[g v] w IH]; simpl; auto. intros E. destruct (Nat.eqb f g); auto. Qed.

(* The same answer, what it told, the cells made and the checks kept:
   the asker goes on alike. *)
Theorem answer_and_change_suffice s t q r s1 t1 w n k o s2 :
  alike s t ->
  asked improve final rule declare s (Ruled q) (Gives r) s1 -> asked improve final rule declare t (Ruled q) (Gives r) t1 ->
  facts s1 = w ++ facts s -> facts t1 = w ++ facts t -> cells s1 = cells s + n -> cells t1 = cells t + n ->
  waiting s1 = waiting t1 ->
  run improve final rule declare s1 (k r) o s2 -> exists t2, run improve final rule declare t1 (k r) o t2 /\ alike s2 t2.
Proof.
  intros A H1 H2 F1 F2 C1 C2 W R.
  apply (readings_decide improve final rule declare rule_ext s1 (k r) o s2 t1 R).
  destruct (asked_frame _ _ _ _ H1) as [S1 [X1 O1]]. destruct (asked_frame _ _ _ _ H2) as [S2 [X2 O2]].
  destruct A as [Ff [Fc [Fs [Fx [Fo Fw]]]]].
  split; [intros f; rewrite F1, F2; apply find_front; auto |].
  split; [lia |]. split; [congruence |]. split; [congruence |]. split; congruence.
Qed.

End Effects.

(* The inner question reads the type of variable 0; where it is 1 it tells
   fact 0, and in both scopes it answers 0. The asker then reads fact 0:
   it is there in one scope and the asker waits in the other. *)
Definition tells_where_one : (nat -> option nat) -> nat -> prog :=
  fun _ _ => Ask (TypeAt 0) (fun r => match r with Ok 1 => Tell 0 1 (fun _ => Ret (Ok 0)) | _ => Ret (Ok 0) end).

Definition asks_then_reads : prog := Ask (Ruled 0) (fun _ => Ask (Final 0) Ret).

Definition plain_question : nat -> declared := fun _ => Declared One (fun a b => if Nat.eqb a b then Some a else None) (fun _ => true) None.

Theorem answer_alone_is_not_enough :
  let all_final := fun (_ _ : nat) => true in
  let same := fun (_ a b : nat) => if Nat.eqb a b then Some a else None in
  let s := State [] 0 [Binding 1 None None] [] [] [] in
  let t := State [] 0 [Binding 2 None None] [] [] [] in
  run same all_final tells_where_one plain_question s asks_then_reads (Gives (Ok 1)) (State [(0, 1)] 0 [Binding 1 None None] [] [] []) /\
  run same all_final tells_where_one plain_question t asks_then_reads (Stops (Waits 0)) t.
Proof.
  cbv zeta. split.
  - eapply run_ask.
    + replace (State [(0, 1)] 0 [Binding 1 None None] [] [] []) with
        (if refused (Ok 0) then undo (State [] 0 [Binding 1 None None] [] [] [])
                                  (closed (State [] 0 [Binding 1 None None] [] [] []) (State [(0, 1)] 0 [Binding 1 None None] [] [(0, None)] []))
         else closed (State [] 0 [Binding 1 None None] [] [] []) (State [(0, 1)] 0 [Binding 1 None None] [] [(0, None)] [])) by reflexivity.
      change (Gives (Ok 0)) with (Gives (match Ok 0 with Ok v => if passes (plain_question 0) v then Ok v else Refused not_passed | r => r end)).
      apply asked_ruled; [reflexivity | |].
      apply rounds_found; [| simpl; auto].
      eapply run_ask; [apply asked_here; reflexivity |]. simpl.
      eapply run_tell; [reflexivity | apply wake_none; reflexivity | constructor].
      intros; reflexivity.
    + eapply run_ask; [apply asked_here; reflexivity | constructor].
  - eapply run_ask.
    + replace (State [] 0 [Binding 2 None None] [] [] []) with
        (if refused (Ok 0) then undo (State [] 0 [Binding 2 None None] [] [] []) (closed (State [] 0 [Binding 2 None None] [] [] []) (opened 0 None (State [] 0 [Binding 2 None None] [] [] []))) else closed (State [] 0 [Binding 2 None None] [] [] []) (opened 0 None (State [] 0 [Binding 2 None None] [] [] []))) at 2 by reflexivity.
      change (Gives (Ok 0)) with (Gives (match Ok 0 with Ok v => if passes (plain_question 0) v then Ok v else Refused not_passed | r => r end)).
      apply asked_ruled; [reflexivity | |].
      apply rounds_found; [| simpl; auto].
      eapply run_ask; [apply asked_here; reflexivity | constructor].
      intros; reflexivity.
    + apply run_ask_stops. apply asked_here. reflexivity.
Qed.
