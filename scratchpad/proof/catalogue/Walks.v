(* Group 8 of the catalogue: walks, logs, whole blocks.

   A log a walk writes reaches the rule that reads it in answers: each
   part's question answers what it logged, and the end rule joins what its
   parts gave. A set told by many rules cannot be sealed by its boundary,
   which cannot read it before it is final (Library.v). The place of a
   log entry is part of the entry, so the order of the walk does not
   decide the order of the log.

   - 8.1 `replay_once`: a linear variable used at two places is refused,
     the refusal carrying both places, whichever part was walked first;
     used once, it passes.
   - 8.2 `branches_disagree`: two branches of a match, one uses x: the
     analysis at their meeting refuses, carrying both ends.
   - 8.3 `spent_on_the_path`: what is spent before a point of a path is
     told, final, once every part before the point is walked; read on the
     path after the use, x is spent, with its place; on a sibling path, it
     is not; before the point is sealed, the search waits.
   - 8.4 `quiet_walk`: a walk under a quiet context logs no use, and the
     cell it found stays.
   - 8.5 `in_front`: a call that gives a new value makes a hole and
     answers it; the statement binds it in front of itself by a
     definition for the rest, which reads it there. The binding travels
     in the answer: told into a fact the block owns, it is refused, since
     an owned fact holds no hole.
   - 8.6 `passes_in_order`: no body sees a member declared after it;
     positivity, which reads every constructor, waits until all are told.
   - 8.7 `copies`: a copy is a question keyed by member and value: asked
     twice it is walked once; a copy that demands a larger one of itself
     is refused, by a context of the copies in work, and does not run on.
   - 8.8 `actions`: f and g call each other and g acts: both act, g with
     rank 1 and f with rank 2, the end rule's own loop over what was told.
   - 8.9 `mentions_checked`: f(n) = f(n.pred) with the list [0] passes;
     f(n) = f(n) is refused.
   - 8.10 `tail_puts_are_one_extent`: a sequence of statements, each
     putting a binding for the rest, is one extent: entering every put,
     running the body and giving back the scope once is the same run,
     whatever its outcome. An implementation may hold one mark for all.
   - 8.11 `stopped_not_answered`: a recursion as deep as the term, with too
     small a budget, stops, and gives no answer; with enough, it answers
     (`budget_only_refuses`, DBounds.v).

   8.12 (an evaluation machine with its stack in the heap) and 8.13 (a
   collection of what one run made) are about how an implementation
   stores what is open and what is made. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DBounds DCore.
From Catalogue Require Import Library.
Import ListNotations.

Definition laws (_ : nat) := Once.
Definition Runs rule s p o t := block_runs laws plain no_cells rule p s o t.
Definition no_rule (_ : nat) := refuse.

(* ------------------------------------------------------------- 8.1 *)

(* A part of the member answers the places it used x at. *)
Definition part_uses (place : nat) : prog := give (member place).

(* The replay at the member's end: x is linear, used at one place. *)
Definition replay (parts : list nat) : prog :=
  (fix gather (ps : list nat) (acc : nat) : prog :=
     match ps with
     | [] => match members acc with [_] => give 0 | _ => Ret (Refused acc) end
     | p :: rest => ask (Ruled p []) (fun u => gather rest (Nat.lor acc u))
     end) parts 0.

Theorem replay_once :
  Runs part_uses empty (replay [5; 3]) (Gives (Refused (set_of [3; 5]))) empty /\
  Runs part_uses empty (replay [3; 5]) (Gives (Refused (set_of [3; 5]))) empty /\
  Runs part_uses empty (replay [3]) (Gives (Ok 0)) empty.
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------- 8.2 *)

Definition branch_1 := 1.
Definition branch_2 := 2.
Definition end_1 := 11.
Definition end_2 := 12.

(* Each branch answers the variables it used; at the meeting they agree,
   or the meeting refuses with both ends. *)
Definition branches (uses_1 uses_2 : nat) (q : nat) : prog :=
  if Nat.eqb q branch_1 then give uses_1 else give uses_2.

Definition meeting : prog :=
  ask (Ruled branch_1 []) (fun a => ask (Ruled branch_2 []) (fun b =>
    if Nat.eqb a b then give 0 else Ret (Refused (100 * end_1 + end_2)))).

Theorem branches_disagree :
  Runs (branches (member 0) 0) empty meeting (Gives (Refused 1112)) empty /\
  Runs (branches (member 0) (member 0)) empty meeting (Gives (Ok 0)) empty.
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------- 8.3 *)

Definition path := 4.
Definition spent_before (p : nat) := 30 + p.

(* Is x spent on the path in force, before this point: the place, or 0. *)
Definition is_spent : prog :=
  in_force path (fun p => final_of (spent_before p) (fun v => give (match members v with [place] => place | _ => 0 end))).

Theorem spent_on_the_path :
  Runs no_rule empty
    (put (Context path (Some 1)) (tell (spent_before 2) (set_of [7]) is_spent) (fun in_arm_1 =>
     put (Context path (Some 2)) (tell (spent_before 3) 0 is_spent) (fun in_arm_2 => give (10 * in_arm_1 + in_arm_2))))
    (Gives (Ok 70)) (State [(named (spent_before 3), 0); (named (spent_before 2), set_of [7])] [0] [] [] [] [] []) /\
  Runs no_rule empty (Put (Context path (Some 1)) is_spent Ret) (Stops (Waits (named (spent_before 2)))) empty.
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------- 8.4 *)

Definition quiet := 5.
Definition used_y := 40.

Definition log_use (k : prog) := in_force quiet (fun q => if Nat.eqb q 0 then tell used_y 1 k else k).
Definition proof_walk : prog := ask (NewCell Hole) (fun c => tell_cell c 3 (log_use (give c))).

Theorem quiet_walk :
  let c := cell_name Hole [the_block] [1; 0] in
  Runs no_rule empty (Put (Context quiet (Some 1)) proof_walk Ret) (Gives (Ok c)) (State [(made c, 3)] [0] [] [] [] [] []) /\
  Runs no_rule empty proof_walk (Gives (Ok c)) (State [(named used_y, 1); (made c, 3)] [0] [] [] [] [] []).
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------- 8.5 *)

(* g(x) gives a new value: it makes a hole and answers it. The statement
   binds it in front of itself by putting a definition for the rest,
   which reads it there. Told into a fact the block owns instead, it is
   refused: an owned fact holds no hole. Here a value is the cell it
   names (`names_itself`). *)
Definition in_front_of := 50.
Definition g_of_x := 1.
Definition names_itself (v : nat) : list nat := [v].

Definition hoisting (q : nat) : prog :=
  if Nat.eqb q g_of_x then ask (NewCell Hole) (fun t => tell_cell t 9 (give t)) else refuse.

Definition bound_in_front : prog :=
  ask (Ruled g_of_x []) (fun t => put (Define 0 t) (ask (ValueAt 0) give) give).
Definition told_in_front : prog :=
  ask (Ruled g_of_x []) (fun t => tell in_front_of t (give t)).

Theorem in_front :
  let t := cell_name Hole [key_of g_of_x []; the_block] [0; 1; 0] in
  block_runs laws plain names_itself hoisting bound_in_front empty (Gives (Ok (S t))) (with_facts [(made t, 9)]) /\
  block_runs laws plain names_itself hoisting told_in_front empty (Gives (Refused conflicted)) empty.
Proof. intros t. conj_split; runs. Qed.

(* ------------------------------------------------------------- 8.6 *)

Definition visible := 6.
Definition type_of (m : nat) := 60 + m.
Definition constructors_told := 65.

Definition reads_member (j : nat) (k : prog) : prog :=
  in_force visible (fun v => if Nat.leb v j then refuse else final_of (type_of j) (fun _ => k)).

Definition positivity : prog := final_of constructors_told (fun _ => give 1).

Theorem passes_in_order :
  let declared := State [(named constructors_told, 0); (named (type_of 2), 0); (named (type_of 1), 0)] [0] [] [] [] [] [] in
  Runs no_rule declared (Put (Context visible (Some 1)) (reads_member 2 (give 0)) Ret) (Gives (Refused 0)) declared /\
  Runs no_rule declared (Put (Context visible (Some 2)) (reads_member 1 (give 0)) Ret) (Gives (Ok 0)) declared /\
  Runs no_rule declared positivity (Gives (Ok 1)) declared /\
  Runs no_rule (State [(named (type_of 1), 0)] [0] [] [] [] [] []) positivity (Stops (Waits (named constructors_told)))
    (State [(named (type_of 1), 0)] [0] [] [] [] [] []).
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------- 8.7 *)

Definition copies_in_work := 7.
Definition walked (n : nat) := 70 + n.
Definition copy (n : nat) := 10 + n.

Definition copying (q : nat) : prog := tell (walked (q - 10)) 1 (give 0).

Definition growing (q : nat) : prog :=
  let n := q - 10 in
  in_force copies_in_work (fun w =>
    if andb (negb (Nat.eqb w 0)) (Nat.ltb (pred w) n) then refuse
    else Put (Context copies_in_work (Some n)) (Ask (Ruled (copy (S n)) []) Ret) Ret).

Theorem copies :
  Runs copying empty (ask (Ruled (copy 0) []) (fun _ => ask (Ruled (copy 1) []) (fun _ => ask (Ruled (copy 0) []) give)))
    (Gives (Ok 0)) (State [(named (walked 1), 1); (named (walked 0), 1)] [0] [] [] [] [] []) /\
  Runs growing empty (Ask (Ruled (copy 0) []) Ret) (Gives (Refused 0)) empty.
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------- 8.8 *)

Definition calls (m : nat) := 85 + m.
Definition rank (m : nat) := 90 + m.
Definition f_ := 0.
Definition g_ := 1.

Definition step_ranks (direct : nat -> bool) (callee : nat -> nat) (r : nat -> nat) (m : nat) : nat :=
  if direct m then 1 else match r (callee m) with 0 => 0 | k => S k end.

Fixpoint ranks (n : nat) (direct : nat -> bool) (callee : nat -> nat) : nat -> nat :=
  match n with 0 => fun _ => 0 | S n => step_ranks direct callee (ranks n direct callee) end.

Definition settle_actions : prog :=
  final_of (calls f_) (fun cf => final_of (calls g_) (fun cg =>
    let direct m := Nat.eqb m g_ in
    let callee m := if Nat.eqb m f_ then cf else cg in
    let r := ranks 3 direct callee in
    tell (rank f_) (r f_) (tell (rank g_) (r g_) (give 0)))).

Theorem actions :
  Runs no_rule (State [(named (calls g_), f_); (named (calls f_), g_)] [0] [] [] [] [] []) settle_actions (Gives (Ok 0))
    (State [(named (rank g_), 1); (named (rank f_), 2); (named (calls g_), f_); (named (calls f_), g_)] [0] [] [] [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 8.9 *)

Definition mention := 95.        (* the first argument of f's call: 1 smaller, 0 the same *)
Definition stated_decreasing := 96.

Definition check_mentions : prog :=
  final_of stated_decreasing (fun _ => final_of mention (fun m => if Nat.eqb m 1 then give 0 else refuse)).

Theorem mentions_checked :
  Runs no_rule (State [(named mention, 1); (named stated_decreasing, 0)] [0] [] [] [] [] []) check_mentions (Gives (Ok 0))
    (State [(named mention, 1); (named stated_decreasing, 0)] [0] [] [] [] [] []) /\
  Runs no_rule (State [(named mention, 0); (named stated_decreasing, 0)] [0] [] [] [] [] []) check_mentions (Gives (Refused 0))
    (State [(named mention, 0); (named stated_decreasing, 0)] [0] [] [] [] [] []).
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------ 8.10 *)

Definition nest (ps : list Design.put) (body : prog) : prog := fold_right (fun p b => Put p b Ret) body ps.

Fixpoint enter_all (ps : list Design.put) (s : state) : option state :=
  match ps with [] => Some s | p :: rest => match enter p s with Some s1 => enter_all rest s1 | None => None end end.

Lemma restore_restore s s' s1 : restore s (restore s' s1) = restore s s1.
Proof. reflexivity. Qed.

Lemma restore_after improve final cells rule declare s p o s1 :
  run improve final cells rule declare s p o s1 -> restore s s1 = s1.
Proof.
  intros H. destruct (extent improve final cells rule declare _ _ _ _ H) as [e1 [e2 [e3 e4]]].
  destruct s, s1; unfold restore; simpl in *; subst; reflexivity.
Qed.

Theorem tail_puts_are_one_extent improve final cells rule declare ps : forall s s0 body o s2,
  enter_all ps s = Some s0 ->
  (run improve final cells rule declare s (nest ps body) o s2 <->
   exists s1, run improve final cells rule declare s0 body o s1 /\ s2 = restore s s1).
Proof.
  induction ps as [|p ps IH]; simpl; intros s s0 body o s2 E.
  - inversion E; subst. split.
    + intros H. exists s2. split; auto. symmetry. eapply restore_after; eauto.
    + intros [s1 [H e]]. subst. rewrite (restore_after _ _ _ _ _ _ _ _ _ H). exact H.
  - destruct (enter p s) as [s'|] eqn:e; [| discriminate]. split.
    + intros H. inversion H; subst; try congruence.
      * match goal with He : enter p s = Some ?x, Hb : run _ _ _ _ _ ?x (nest ps body) _ _,
                        Hk : run _ _ _ _ _ (restore _ _) (Ret _) _ _ |- _ =>
          rewrite e in He; inversion He; subst; inversion Hk; subst;
          destruct (proj1 (IH _ s0 body _ _ E) Hb) as [s1 [H1 e1]] end.
        exists s1. split; auto. subst. reflexivity.
      * match goal with He : enter p s = Some ?x, Hb : run _ _ _ _ _ ?x (nest ps body) _ _ |- _ =>
          rewrite e in He; inversion He; subst;
          destruct (proj1 (IH _ s0 body _ _ E) Hb) as [s1 [H1 e1]] end.
        exists s1. split; auto. subst. reflexivity.
    + intros [s1 [H1 e1]]. subst.
      assert (B : run improve final cells rule declare s' (nest ps body) o (restore s' s1))
        by (apply (proj2 (IH s' s0 body o (restore s' s1) E)); eauto).
      destruct o as [r | t].
      * eapply run_put; [exact e | exact B |]. rewrite restore_restore. constructor.
      * rewrite <- (restore_restore s s' s1). eapply run_put_stops; [exact e | exact B].
Qed.

(* ------------------------------------------------------------ 8.11 *)

Definition nested (q : nat) : prog :=
  match q with 0 => give 0 | S n => ask (Ruled n []) (fun v => give (S v)) end.

Theorem stopped_not_answered :
  (exists s, go (improve_by laws) (final_by laws) no_cells nested plain false 10 (TRun (Ask (Ruled 50 []) Ret)) empty = Some (Stops Bounded, s)) /\
  (exists s, go (improve_by laws) (final_by laws) no_cells nested plain false 1000 (TRun (Ask (Ruled 50 []) Ret)) empty = Some (Gives (Ok 50), s)).
Proof. split; eexists; vm_compute; reflexivity. Qed.
