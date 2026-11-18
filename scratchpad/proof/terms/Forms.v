(* Terms and values: why there are two forms, and why the second is a
   term with its environment, its parts under binders kept as closures.

   One form would have to be both:
   - canonical, one object for each meaning, because a key and the store
     keep a shape once and compare by it (`Shape.v`, "equal by its shape
     is the same object"); and
   - cheap to step, because a step puts an argument in for a variable of
     a body, and its cost must follow what is read, not the size of the
     body (the cost criterion).

   - `canonical_pays_the_body`: a canonical form of a body with the
     argument put in holds, for a body of n nodes over its variable, n
     objects that are in neither the body nor the argument. A store that
     keeps each shape once must make every one of them at the step: the
     cost is the size of the body, whatever is read of it after.
   - `closures_are_not_canonical`: a closure (the body with the values
     around it) is made in one step, and two closures with one meaning are
     two objects: they are alike (`Terms.alike_quote`) and differ.

   So no one form is both; two are forced. The first is the term
   (canonical: keys, the store, what the kernel is shown). The second
   differs from it in two things only, each forced: a variable by level
   (`Own.v`: opening a variable rewrites nothing) and a part under
   binders kept with the values around it (here). Both forms are the same
   struct of each kind at two phases, so the second costs no declaration:
   the engine derives it from `map` (`Terms.v`).

   A value is not "computed as far as it goes": `Value::made` takes no
   step, and each step is asked for (`Unfold`, `head`). That is the least
   too: a step taken where nothing reads it is work no question asked
   ("only what was asked for exists"); argued, not proved. Reuse of what
   was computed (the value of a closed term kept) and comparing without
   opening every definition (a definition opened only by a step that is
   asked for) follow from the same two choices; argued. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Terms.
Import ListNotations.
Set Warnings "-register-all".

Section Forms.
Variable outline : Type.
Variables s z : outline.

Fixpoint size (t : term outline) : nat :=
  match t with Node _ ps => S (list_sum (map size ps)) | _ => 1 end.

(* The term and every part of it, at any depth. *)
Fixpoint subterms (t : term outline) : list (term outline) :=
  match t with Node _ ps => t :: flat_map subterms ps | _ => [t] end.

(* A body of `n` nodes of a kind with one part, over the variable. *)
Fixpoint chain (n : nat) (x : term outline) : term outline :=
  match n with 0 => x | S n => Node s [chain n x] end.

Lemma size_chain n x : size (chain n x) = n + size x.
Proof. induction n; simpl; auto. rewrite IHn. lia. Qed.

Lemma chain_in_subterms n k x : k <= n -> In (chain k x) (subterms (chain n x)).
Proof.
  induction n as [|n IH]; intros L; simpl.
  - replace k with 0 by lia. destruct x; simpl; auto.
  - destruct (Nat.eq_dec k (S n)) as [-> | N]; [left; auto |]. right.
    rewrite app_nil_r. apply IH. lia.
Qed.

Lemma subterms_chain_var n y : In y (subterms (chain n (Var 0))) -> exists j, j <= n /\ y = chain j (Var 0).
Proof.
  induction n as [|n IH]; simpl; intros I.
  - destruct I as [<- | []]. exists 0. auto.
  - destruct I as [<- | I]; [exists (S n); auto |]. rewrite app_nil_r in I.
    destruct (IH I) as [j [L E]]. exists j. split; [lia | auto].
Qed.

Lemma chain_not_var k j : 1 <= k -> chain k (@Node outline z []) <> chain j (Var 0).
Proof.
  revert j. induction k as [|k IH]; intros j L E; [lia |].
  destruct j as [|j]; simpl in E; [discriminate |].
  inversion E. destruct k as [|k].
  - destruct j; simpl in *; [discriminate | inversion H0; auto].
  - eapply IH; [lia | eauto].
Qed.

(* Put `Node z []` in for the variable of `chain n (Var 0)`: the result is
   `chain n (Node z [])`. Its subterms `chain k (Node z [])` for k from 1
   to n are n distinct objects, in neither the body nor the argument. *)
Theorem canonical_pays_the_body n :
  let body := chain n (Var 0) in
  let argument := @Node outline z [] in
  let made := map (fun k => chain k argument) (seq 1 n) in
  length made = n /\ NoDup made /\
  (forall y, In y made -> In y (subterms (chain n argument))) /\
  (forall y, In y made -> ~ In y (subterms body) /\ ~ In y (subterms argument)).
Proof.
  intros body argument made. split; [unfold made; rewrite length_map, length_seq; auto |]. split.
  - unfold made. apply NoDup_map_NoDup_ForallPairs; [| apply seq_NoDup].
    intros a b _ _ E. pose proof (f_equal size E) as F. rewrite !size_chain in F. lia.
  - split.
    + intros y I. unfold made in I. apply in_map_iff in I. destruct I as [k [<- K]]. apply in_seq in K.
      apply chain_in_subterms. lia.
    + intros y I. unfold made in I. apply in_map_iff in I. destruct I as [k [<- K]]. apply in_seq in K. split.
      * intros J. destruct (subterms_chain_var n _ J) as [j [_ E]]. eapply chain_not_var; [| exact E]. lia.
      * unfold argument. simpl. intros [E | []]. pose proof (f_equal size E) as F.
        rewrite size_chain in F. simpl in F. lia.
Qed.
(* Two closures with one meaning: a constant function made by a call
   (its environment holds the constant, its body the variable) and the
   same written (no environment, the constant in its body). One step made
   each; they are two objects, read back alike at every depth. *)
Theorem closures_are_not_canonical slots depth content d :
  let made := @Clo outline 1 [VNode z []] (Var 1) in
  let written := @Clo outline 1 [] (Node z []) in
  made <> written /\ quote slots depth content d made = quote slots depth content d written.
Proof. simpl. split; [intros E; inversion E | reflexivity]. Qed.
End Forms.
