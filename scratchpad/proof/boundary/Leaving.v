(* What leaves: the block the kernel admits.

   The elaborator and the kernel are two languages, each over a store of
   its own. The elaborator hands the kernel a term; the kernel's rules
   check it and tell what later blocks read. The elaborator's store
   (unknowns, logs, memos, checks kept) is not the kernel's state, so no
   kernel run reads it.

   - `untold_stays_untold`: in a language none of whose rules tells a
     fact, no run of any program that does not tell it changes it, by any
     path: a question, a check woken, an attempt taken back. So where
     only the kernel's rule of admission tells that a block is admitted,
     only a run of the kernel can make it so. This is what Rust's private
     constructor of `Admitted` holds in the real compiler, said of the
     rules: the right to tell a fact is whose rules name it.
   - `only_the_kernel_admits`: the kernel's rule of admission tells it;
     the elaborator, whatever it runs, does not.
   - `what_leaves_is_read`: a later block's check reads the admitted
     block's type, its body (it unfolds it) and a fact told of it (a
     rank): a change in any one changes its answer, so each must leave;
     a change in what only the elaborator kept changes nothing.
   - `the_way_leaves`: checking a block again with the kernel alone (the
     next run, or a checker of its own) needs the way the search took,
     which the kernel follows and does not find: with it the check
     passes; without it, it waits for it, and gives no answer.

   What must leave a block, then: the term the kernel confirmed, its
   type, the facts told of it that later blocks read, the way the
   kernel followed, and for the next run what the block read of others
   (its record, `reuse_is_sound` in DReuse.v). *)
From Stdlib Require Import List Arith Lia.
From Stdlib Require Cantor.
From Proof Require Import Design DCore DSimulate Library.
Import ListNotations.

(* --------------------------------------- a fact no rule tells stays *)

Section Untold.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
Variable admitted : fact.

Definition tells_not (st : step) : Prop := match st with STell f _ => f <> admitted | _ => True end.
Hypothesis rules_tell_not : forall q, only tells_not (rule q).

Definition kept (s s1 : state) := find (facts s1) (fact_code admitted) = find (facts s) (fact_code admitted).

Lemma fact_code_injective a b : fact_code a = fact_code b -> a = b.
Proof.
  destruct a as [b1 n1|m1], b as [b2 n2|m2]; cbn [fact_code]; intros e; try lia.
  - assert (E : Cantor.to_nat (b1, n1) = Cantor.to_nat (b2, n2)) by lia.
    apply (f_equal Cantor.of_nat) in E. rewrite !Cantor.cancel_of_to in E. inversion E. auto.
  - f_equal. lia.
Qed.

Lemma tell_keeps s f v s1 : tell_fact improve s f v = Some s1 -> f <> fact_code admitted -> kept s s1.
Proof.
  unfold tell_fact, kept. intros e n. apply Nat.eqb_neq in n. rewrite Nat.eqb_sym in n.
  destruct (find (facts s) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|];
    inversion e; subst; simpl; try rewrite n; auto.
Qed.

Lemma told_keeps s f v s1 : told improve cells_of s f v = Some s1 -> tells_not (STell f v) -> kept s s1.
Proof.
  intros T N. apply (tell_keeps _ _ _ _ (told_tell _ _ _ _ _ _ T)).
  intros e. apply fact_code_injective in e. subst. apply N. reflexivity.
Qed.

Lemma reading_keeps s q o s1 : reading improve final s q = Some (o, s1) -> kept s s1.
Proof. unfold kept. destruct q; simpl; intros e; inversion e; subst; auto. Qed.

Ltac keep_eq := unfold kept in *; simpl in *; try congruence.

Theorem untold_stays_untold :
  forall s p o s1, run improve final cells_of rule declare s p o s1 -> only tells_not p -> kept s s1.
Proof.
  apply (run_induction improve final cells_of rule declare
    (fun s p o s1 _ => only tells_not p -> kept s s1)
    (fun s p o s1 _ => only tells_not p -> kept s s1)
    (fun s o s1 _ => kept s s1)
    (fun s q o s1 _ => kept s s1)
    (fun s q a o s1 _ => kept s s1)
    (fun s q us a o s1 _ => kept s s1)
    (fun s cs o s1 _ => kept s s1)).
  (* run *)
  - intros. keep_eq.
  - intros s q k r s1 o s2 _ _ IHa _ IHr O. inversion O; subst. specialize (IHr ltac:(auto)). keep_eq.
  - intros. keep_eq.
  - intros s q k o s1 _ _ IHr O. inversion O; subst. specialize (IHr ltac:(auto)). keep_eq.
  - intros s f v k s1 s2 o s3 T _ IHw _ IHr O. inversion O; subst. specialize (IHr ltac:(auto)).
    pose proof (told_keeps _ _ _ _ T ltac:(auto)). keep_eq.
  - intros s f v k s1 t s2 T _ IHw O. inversion O; subst. pose proof (told_keeps _ _ _ _ T ltac:(auto)). keep_eq.
  - intros. keep_eq.
  - intros s q us a k s1 o s2 _ _ IHc _ IHr O. inversion O; subst. specialize (IHr ltac:(auto)). keep_eq.
  - intros. keep_eq.
  - intros s q us a k o s1 _ _ IHr O. inversion O; subst. specialize (IHr ltac:(auto)). keep_eq.
  - intros s p body k s0 r s1 o s2 e _ IHb _ IHr O. inversion O; subst.
    specialize (IHr ltac:(auto)). specialize (IHb ltac:(auto)).
    destruct (enter_open _ _ _ e) as [_ [F _]]. keep_eq.
  - intros s p body k s0 t s1 e _ IHb O. inversion O; subst. specialize (IHb ltac:(auto)).
    destruct (enter_open _ _ _ e) as [_ [F _]]. keep_eq.
  - intros s p body k o s2 _ _ IHr O. inversion O; subst. specialize (IHr ltac:(auto)). keep_eq.
  - intros s body k v s1 s2 o s3 _ IHt _ IHw _ IHr O. inversion O; subst.
    specialize (IHr ltac:(auto)). specialize (IHt ltac:(auto)). keep_eq.
  - intros s body k v s1 t s2 _ IHt _ IHw O. inversion O; subst. specialize (IHt ltac:(auto)). keep_eq.
  - intros s body k d s1 o s2 T _ _ IHr O. inversion O; subst. specialize (IHr ltac:(auto)).
    rewrite (undo_tried _ _ _ _ _ _ _ _ _ T) in IHr. keep_eq.
  - intros s body k a b p s1 o s2 T _ _ IHr O. inversion O; subst. specialize (IHr ltac:(auto)).
    rewrite (undo_tried _ _ _ _ _ _ _ _ _ T) in IHr. keep_eq.
  - intros s body k t s1 T _ _ O. rewrite (undo_tried _ _ _ _ _ _ _ _ _ T). keep_eq.
  (* tried *)
  - intros s body o s1 _ _ IHr O. auto.
  - intros s body v s1 o s2 _ _ IHr _ IHl O. specialize (IHr O). keep_eq.
  - intros s body o s1 _ _ IHr _ O. specialize (IHr O). keep_eq.
  (* labels *)
  - intros. keep_eq.
  - intros. keep_eq.
  - intros s c s1 o s2 _ _ _ IHc _ IHl. keep_eq.
  - intros s c t s1 _ _ _ IHc. keep_eq.
  (* asked *)
  - intros s q o s1 e. apply (reading_keeps _ _ _ _ e).
  - intros s q us v r s1 _ _ R IH _. destruct (refused r).
    + rewrite (undo_closed_rounds _ _ _ _ _ _ _ _ _ _ _ R). keep_eq.
    + keep_eq.
  - intros s q us v d s1 c _ _ R _ _. rewrite (undo_closed_rounds _ _ _ _ _ _ _ _ _ _ _ R). keep_eq.
  - intros s q us v t s1 _ _ R _. rewrite (undo_closed_rounds _ _ _ _ _ _ _ _ _ _ _ R). keep_eq.
  - intros. keep_eq.
  - intros. keep_eq.
  - intros. keep_eq.
  (* rounds *)
  - intros s q a r s1 _ IH _. specialize (IH (rules_tell_not q)). keep_eq.
  - intros s q x v s1 y o s2 _ _ _ _ _ _ IH. auto.
  - intros s q x v s1 y c _ IH _ _ _. specialize (IH (rules_tell_not q)). keep_eq.
  - intros s q a t s1 _ IH. specialize (IH (rules_tell_not q)). keep_eq.
  (* checked *)
  - intros. keep_eq.
  - intros. keep_eq.
  - intros. keep_eq.
  - intros. keep_eq.
  (* wake *)
  - intros. keep_eq.
  - intros. keep_eq.
  - intros. keep_eq.
  - intros. keep_eq.
  - intros. keep_eq.
Qed.

End Untold.

(* ------------------------------------------ admitting, and what leaves *)

Definition laws (_ : nat) := Once.
Definition Runs rule s p o t := block_runs laws plain no_cells rule p s o t.

Definition admitted_b := 90.   (* that block b is admitted *)
Definition type_b := 91.
Definition body_b := 92.
Definition rank_b := 93.
Definition way_b := 94.        (* the way the elaborator's search took, which the kernel follows *)
Definition admit := 1.
Definition later := 2.
Definition again := 3.

(* The kernel: admitting b checks what it is shown and tells that b is
   admitted; a later block reads b's type, body and rank; checking b again
   follows the way. *)
Definition kernel (q : nat) : prog :=
  match q with
  | 1 => final_of type_b (fun t => final_of body_b (fun v => if Nat.eqb t 1 then tell admitted_b 1 (give 0) else refuse))
  | 2 => final_of type_b (fun t => final_of body_b (fun v => final_of rank_b (fun r => give (100 * t + 10 * v + r))))
  | 3 => final_of way_b (fun w => final_of body_b (fun v => if Nat.eqb w v then give 0 else refuse))
  | _ => refuse
  end.

(* The elaborator: it searches, solves, keeps checks; it tells no
   admission. *)
Definition elaborator (q : nat) : prog :=
  match q with
  | 1 => tell body_b 4 (tell way_b 4 (give 0))
  | _ => refuse
  end.

Ltac onlies :=
  repeat match goal with
  | |- only _ (Ret _) => apply only_ret
  | |- only _ (Tell (Owned _ _) _ _) => apply only_tell; [unfold tells_not, admitted_b, body_b, way_b; discriminate |]
  end.

Lemma elaborator_tells_not q : only (tells_not (Owned the_block admitted_b)) (elaborator q).
Proof. unfold elaborator, tell, give, refuse, on_ok. destruct q as [|[|q]]; onlies. Qed.

Theorem only_the_kernel_admits :
  Runs kernel (State [(named body_b, 4); (named type_b, 1)] [0] [] [] [] [] []) (Ask (Ruled admit []) Ret) (Gives (Ok 0))
    (State [(named admitted_b, 1); (named body_b, 4); (named type_b, 1)] [0] [] [] [] [] []) /\
  (forall s p o s1, run (improve_by laws) (final_by laws) no_cells elaborator plain s p o s1 -> only (tells_not (Owned the_block admitted_b)) p ->
     find (facts s1) (named admitted_b) = find (facts s) (named admitted_b)).
Proof.
  split; [runs |]. intros s p o s1 H O.
  exact (untold_stays_untold _ _ no_cells elaborator plain (Owned the_block admitted_b) elaborator_tells_not s p o s1 H O).
Qed.

Definition leaves (t v r : nat) := State [(named rank_b, r); (named body_b, v); (named type_b, t)] [0] [] [] [] [] [].

Theorem what_leaves_is_read :
  Runs kernel (leaves 1 4 2) (Ask (Ruled later []) Ret) (Gives (Ok 142)) (leaves 1 4 2) /\
  Runs kernel (leaves 2 4 2) (Ask (Ruled later []) Ret) (Gives (Ok 242)) (leaves 2 4 2) /\
  Runs kernel (leaves 1 5 2) (Ask (Ruled later []) Ret) (Gives (Ok 152)) (leaves 1 5 2) /\
  Runs kernel (leaves 1 4 3) (Ask (Ruled later []) Ret) (Gives (Ok 143)) (leaves 1 4 3) /\
  Runs kernel (State [(named 95, 7); (named rank_b, 2); (named body_b, 4); (named type_b, 1)] [0] [] [] [] [] []) (Ask (Ruled later []) Ret)
    (Gives (Ok 142)) (State [(named 95, 7); (named rank_b, 2); (named body_b, 4); (named type_b, 1)] [0] [] [] [] [] []).
Proof. conj_split; runs. Qed.

Theorem the_way_leaves :
  Runs kernel (State [(named way_b, 4); (named body_b, 4)] [0] [] [] [] [] []) (Ask (Ruled again []) Ret) (Gives (Ok 0))
    (State [(named way_b, 4); (named body_b, 4)] [0] [] [] [] [] []) /\
  Runs kernel (State [(named body_b, 4)] [0] [] [] [] [] []) (Ask (Ruled again []) Ret) (Stops (Waits (named way_b)))
    (State [(named body_b, 4)] [0] [] [] [] [] []).
Proof. conj_split; runs. Qed.
