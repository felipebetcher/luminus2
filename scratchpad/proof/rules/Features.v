(* A language is a listing of features; a feature is an extension.

   A rule answers questions of one name (`Type`, `Unfold`) for the
   subjects its pattern names (Laws.v), and may be guarded by a fact: it
   reads the fact first and, where nobody told it, declines, and the
   rules after it answer. The engine turns a listing into the rule of each
   question (`rule_of`): under `One`, the rules that name the question,
   the most precise first and, of two with one pattern, the guarded one
   first (`rank`), each passing to the next only by declining; under
   `Every`, each in turn, their answers joined. The engine is the same
   for every listing: a feature adds rules, never code. A guard is a part
   of the pattern: a rule names a subject where its kinds match and its
   fact about the subject is told.

   A feature owns kinds of subject, questions (by name) and facts. It is
   *confined* where each of its rules answers a question it owns, or
   names a kind it owns, or is guarded by a fact it owns.

   - `extension_by_question`: a feature changes no run that asks only
     questions it leaves alone (each of its rules that names the question
     is guarded by a fact of its own about it) and tells none of its facts.
   - `extension`: a confined feature changes no run of a program that
     asks no question it owns or about a kind it owns, and tells no fact
     it owns. Same result, same state, and a run that does not end still
     does not end. The condition is on the feature alone, so it holds
     added to any language, in any order with other features.
   - `unconfined_changes_answers`: a rule that answers a question its
     feature does not own, names no kind it owns, and is unguarded or
     guarded by a fact it does not own, changes the answer to a question
     the feature does not own, for some body, added to the bare engine.
     So confinement is exactly what a feature must meet to be an
     extension of every language, judged by its rules' shapes alone.

   What is assumed: a program of the old language asks only old
   questions and tells only old facts. In the engine this is given by
   types: a rule is generic over the language and names only the types
   it can see, so it cannot write a question or a fact of a feature it
   does not know. *)
From Stdlib Require Import List Arith Lia Bool.
From Proof Require Import Model Laws Runs.
Import ListNotations.

Section Features.
Variable join : nat -> nat -> option nat.

(* What each question is: the name of its kind of question, and the kinds
   of its subject (one kind is the left of two, as in Laws.v). *)
Variable name_of : nat -> nat.
Variable shape_of : nat -> nat * nat.

Inductive law := One | Every.
(* What a question declares, by its name: its law, its answer where no
   rule names the subject, and how two answers join under `Every`. *)
Variable law_of : nat -> law.
Variable otherwise : nat -> prog.
Variable combine : nat -> nat -> nat -> option nat.

Record rule := Rule { answers : nat; pattern_of : Laws.pattern; guard : option (nat -> nat); body : nat -> prog }.

Definition names_question (r : rule) (q : nat) : bool :=
  Nat.eqb (answers r) (name_of q) && names (pattern_of r) (shape_of q).

Definition named (l : list rule) (q : nat) := filter (fun r => names_question r q) l.

(* Where a rule stands in the choice: the precision of its pattern
   first, and of two rules with one pattern, the guarded one first. *)
Definition rank (r : rule) : nat :=
  2 * precision (pattern_of r) + match guard r with Some _ => 1 | None => 0 end.

Definition at_rank (n : nat) (l : list rule) := filter (fun r => Nat.eqb (rank r) n) l.

Definition ranks := [7; 6; 5; 4; 3; 2; 1; 0].

Definition by_precision (l : list rule) := flat_map (fun n => at_rank n l) ranks.

(* A rule, and what answers where it declines. *)
Definition guarded (r : rule) (q : nat) (next : prog) : prog :=
  match guard r with
  | None => body r q
  | Some g => Ask (Fact (g q)) (fun x => match x with Waits _ => next | _ => body r q end)
  end.

Fixpoint chain (l : list rule) (q : nat) : prog :=
  match l with [] => otherwise q | r :: rest => guarded r q (chain rest q) end.

(* A program, then what follows from its result. *)
Fixpoint bind (p : prog) (k : result -> prog) : prog :=
  match p with
  | Ret r => k r
  | Ask q c => Ask q (fun x => bind (c x) k)
  | Tell f v c => Tell f v (fun x => bind (c x) k)
  | Put p b c => Put p b (fun x => bind (c x) k)
  | Attempt b c => Attempt b (fun x => bind (c x) k)
  end.

(* Under `Every`: each rule in turn, its answer joined to those before. *)
Fixpoint every_chain (l : list rule) (q : nat) (acc : option nat) : prog :=
  match l with
  | [] => match acc with None => otherwise q | Some v => Ret (Ok v) end
  | r :: rest =>
      let go := bind (body r q) (fun x =>
        match x with
        | Ok v =>
            match acc with
            | None => every_chain rest q (Some v)
            | Some a => match combine (name_of q) a v with Some u => every_chain rest q (Some u) | None => Ret Wrong end
            end
        | e => Ret e
        end) in
      match guard r with
      | None => go
      | Some g => Ask (Fact (g q)) (fun x => match x with Waits _ => every_chain rest q acc | _ => go end)
      end
  end.

(* The engine: the rule of each question, from a listing. *)
Definition rule_of (l : list rule) (q : nat) : prog :=
  match law_of (name_of q) with
  | One => chain (by_precision (named l q)) q
  | Every => every_chain (named l q) q None
  end.

(* ------------------------------------------------------------ features *)

Record feature := Feature {
  own_kind : nat -> bool;
  own_question : nat -> bool;
  own_fact : nat -> Prop;
  rules_of : list rule;
}.

Definition pattern_owns (F : feature) (p : pattern) : bool :=
  match p with
  | Both a b => own_kind F a || own_kind F b
  | Left a => own_kind F a
  | Right b => own_kind F b
  | Any => false
  end.

Definition guarded_by_own (F : feature) (r : rule) :=
  exists g, guard r = Some g /\ forall q, own_fact F (g q).

Definition confined (F : feature) :=
  forall r, In r (rules_of F) ->
  own_question F (answers r) = true \/ pattern_owns F (pattern_of r) = true \/ guarded_by_own F r.

(* A question that is not the feature's: not of a name it owns, and not
   about a kind it owns. *)
Definition foreign (F : feature) (q : nat) :=
  own_question F (name_of q) = false /\
  own_kind F (fst (shape_of q)) = false /\ own_kind F (snd (shape_of q)) = false.

Lemma names_foreign F p q :
  foreign F q -> names p (shape_of q) = true -> pattern_owns F p = false.
Proof.
  intros [_ [K1 K2]]. destruct (shape_of q) as [x y]. simpl in *.
  destruct p; simpl; [rewrite Bool.andb_true_iff, !Nat.eqb_eq | rewrite Nat.eqb_eq | rewrite Nat.eqb_eq | ];
    intros N; [destruct N; subst; rewrite K1, K2 | subst | subst |]; auto.
Qed.

(* Of a confined feature, a rule that names a foreign question is
   guarded by a fact of the feature. *)
Lemma confined_named F q r :
  confined F -> foreign F q -> In r (named (rules_of F) q) -> guarded_by_own F r.
Proof.
  intros C Fq I. unfold named in I. apply filter_In in I. destruct I as [I N].
  unfold names_question in N. apply Bool.andb_true_iff in N. destruct N as [E N]. apply Nat.eqb_eq in E.
  destruct (C r I) as [O|[O|G]]; auto.
  - destruct Fq as [Q _]. rewrite E in O. congruence.
  - rewrite (names_foreign F _ q Fq N) in O. discriminate.
Qed.

(* ------------------------------------------------------ interleavings *)

Inductive interleave : list rule -> list rule -> list rule -> Prop :=
  | interleave_nil : interleave [] [] []
  | interleave_left r a b c : interleave a b c -> interleave (r :: a) b (r :: c)
  | interleave_right r a b c : interleave a b c -> interleave a (r :: b) (r :: c).

Lemma interleave_app a b : interleave a b (a ++ b).
Proof.
  induction a as [|r a IH]; simpl; [| constructor; auto].
  induction b; constructor; auto.
Qed.

Lemma interleave_join a b c a' b' c' :
  interleave a b c -> interleave a' b' c' -> interleave (a ++ a') (b ++ b') (c ++ c').
Proof. induction 1; intros; simpl; try constructor; auto. Qed.

Lemma interleave_filter f a b c : interleave a b c -> interleave (filter f a) (filter f b) (filter f c).
Proof. induction 1; simpl; try constructor; destruct (f r); try constructor; auto. Qed.

Lemma interleave_precision a b : interleave (by_precision a) (by_precision b) (by_precision (a ++ b)).
Proof.
  unfold by_precision. induction ranks as [|n ns IH]; simpl; [constructor |].
  apply interleave_join; auto. apply interleave_filter, interleave_app.
Qed.

Lemma in_by_precision r l : In r (by_precision l) -> In r l.
Proof. unfold by_precision, at_rank. intros I. apply in_flat_map in I. destruct I as [n [_ I]]. apply filter_In in I. tauto. Qed.

(* ------------------------------------------- a guarded rule declining *)

Section Declining.
Variable skip : nat -> Prop.
Variable q : nat.

Definition declines (r : rule) := exists g, guard r = Some g /\ skip (g q).

Lemma chain_declines a b c :
  interleave a b c -> (forall r, In r b -> declines r) -> rel skip (chain c q) (chain a q).
Proof.
  induction 1 as [|r a b c I IH|r a b c I IH]; intros D; simpl.
  - apply rel_same.
  - unfold guarded. destruct (guard r) as [g|]; [| apply rel_same].
    apply rel_ask. intros x. destruct x; simpl; [apply rel_same | apply rel_same | apply IH; exact D].
  - destruct (D r (or_introl eq_refl)) as [g [G S]]. unfold guarded. rewrite G.
    apply rel_skip; auto. apply IH. intros r0 I0. apply D. right. auto.
Qed.

Lemma rel_bind p k2 k1 : (forall x, rel skip (k2 x) (k1 x)) -> rel skip (bind p k2) (bind p k1).
Proof.
  intros R. induction p; simpl; auto; constructor; auto.
Qed.

Lemma every_declines a b c :
  interleave a b c -> (forall r, In r b -> declines r) ->
  forall acc, rel skip (every_chain c q acc) (every_chain a q acc).
Proof.
  induction 1 as [|r a b c I IH|r a b c I IH]; intros D acc; simpl.
  - apply rel_same.
  - assert (Go : rel skip
      (bind (body r q) (fun x => match x with
        | Ok v => match acc with None => every_chain c q (Some v)
                  | Some a0 => match combine (name_of q) a0 v with Some u => every_chain c q (Some u) | None => Ret Wrong end end
        | e => Ret e end))
      (bind (body r q) (fun x => match x with
        | Ok v => match acc with None => every_chain a q (Some v)
                  | Some a0 => match combine (name_of q) a0 v with Some u => every_chain a q (Some u) | None => Ret Wrong end end
        | e => Ret e end))).
    { apply rel_bind. intros [v| |f]; [| apply rel_same | apply rel_same].
      destruct acc as [a0|]; [destruct (combine (name_of q) a0 v)|]; [apply IH | apply rel_same | apply IH]; auto. }
    destruct (guard r) as [g|]; [| exact Go].
    apply rel_ask. intros [v| |f]; [exact Go | exact Go | apply IH; auto].
  - destruct (D r (or_introl eq_refl)) as [g [G S]]. rewrite G.
    apply rel_skip; auto. apply IH. intros r0 I0. apply D. right. auto.
Qed.

End Declining.

Lemma named_app l m q : named (l ++ m) q = named l q ++ named m q.
Proof. apply filter_app. Qed.

(* A feature leaves a question alone where each of its rules that names
   the question is guarded by a fact of the feature's own about it. *)
Definition leaves (F : feature) (q : nat) :=
  forall r, In r (named (rules_of F) q) -> exists g, guard r = Some g /\ own_fact F (g q).

Lemma confined_leaves F q : confined F -> foreign F q -> leaves F q.
Proof.
  intros C Fq r I. destruct (confined_named F q r C Fq I) as [g [G O]]. eauto.
Qed.

(* The rule of a question a feature leaves alone, with the feature added,
   is the rule without it, but for reading facts of the feature first. *)
Lemma dispatch_declines L F q :
  leaves F q -> rel (own_fact F) (rule_of (L ++ rules_of F) q) (rule_of L q).
Proof.
  intros D. unfold rule_of. rewrite named_app.
  destruct (law_of (name_of q)).
  - apply (chain_declines _ q _ (by_precision (named (rules_of F) q))); [apply interleave_precision |].
    intros r I. apply D. apply in_by_precision. auto.
  - apply (every_declines _ q _ (named (rules_of F) q)); [apply interleave_app | auto].
Qed.

(* --------------------------------------------- a feature is an extension *)

(* Per question: a run that asks only questions the feature leaves alone,
   and tells none of its facts, is the same with the feature. *)
Theorem extension_by_question L F s p r s1 :
  absent (own_fact F) s ->
  (forall q t, occurs join (rule_of L) s p (Asked q t) -> leaves F q) ->
  (forall f, occurs join (rule_of L) s p (Told f) -> ~ own_fact F f) ->
  (run join (rule_of L) s p r s1 <-> run join (rule_of (L ++ rules_of F)) s p r s1).
Proof.
  intros A Q T. apply (runs_agree join (own_fact F) (rule_of L) (rule_of (L ++ rules_of F))); auto.
  intros [q t|f] O; simpl; [apply dispatch_declines; eapply Q; eauto | eapply T; eauto].
Qed.

(* By the shape of the feature's rules alone: a confined feature, and a
   program that asks nothing of it and tells none of its facts. *)
Theorem extension L F s p r s1 :
  confined F ->
  absent (own_fact F) s ->
  (forall q t, occurs join (rule_of L) s p (Asked q t) -> foreign F q) ->
  (forall f, occurs join (rule_of L) s p (Told f) -> ~ own_fact F f) ->
  (run join (rule_of L) s p r s1 <-> run join (rule_of (L ++ rules_of F)) s p r s1).
Proof.
  intros C A Q T. apply extension_by_question; auto.
  intros q t O. apply confined_leaves; eauto.
Qed.

(* ------------------------------------------------ and only a confined one *)

Section Exact.
(* Every question name can be asked of every subject. *)
Hypothesis asking : forall n s, exists q, name_of q = n /\ shape_of q = s.

Definition subject_of (p : pattern) (k : nat) : nat * nat :=
  match p with Both a b => (a, b) | Left a => (a, k) | Right b => (k, b) | Any => (k, k) end.

Lemma names_subject p k : names p (subject_of p k) = true.
Proof. destruct p; simpl; rewrite ?Nat.eqb_refl; auto. Qed.

Definition empty := State [] 0 [] [] [].

Definition alone (r : rule) (b : nat -> prog) := Rule (answers r) (pattern_of r) (guard r) b.

(* The one rule answers, where its guard was told. *)
Lemma alone_answers r q x t :
  names_question r q = true ->
  (forall g, guard r = Some g -> find (facts t) (g q) <> None) ->
  run join (rule_of [alone r (fun _ => Ret (Ok x))]) t (rule_of [alone r (fun _ => Ret (Ok x))] q) (Ok x) t.
Proof.
  intros N G. set (R := rule_of [alone r (fun _ => Ret (Ok x))]).
  assert (Gd : forall next, run join R t (guarded (alone r (fun _ => Ret (Ok x))) q next) (Ok x) t).
  { intros next. unfold guarded. simpl. destruct (guard r) as [g|] eqn:e; [| constructor].
    destruct (find (facts t) (g q)) as [v|] eqn:f; [| destruct (G g eq_refl f)].
    eapply run_ask; [apply asked_here; simpl; rewrite f; reflexivity | constructor]. }
  unfold R at 2. unfold rule_of, named. simpl. unfold names_question in *. simpl. rewrite N.
  destruct (law_of (name_of q)).
  - unfold by_precision, at_rank, rank. simpl.
    destruct (pattern_of r); destruct (guard r); simpl; apply Gd.
  - simpl. destruct (guard r) as [g|] eqn:e; [| constructor].
    destruct (find (facts t) (g q)) as [v|] eqn:f; [| destruct (G g eq_refl f)].
    eapply run_ask; [apply asked_here; simpl; rewrite f; reflexivity | constructor].
Qed.

(* The program that tells the guard's fact of the question, where the
   rule has a guard, and asks the question. *)
Definition asks_after_guard (r : rule) (q : nat) : prog :=
  match guard r with
  | Some g => Tell (g q) 0 (fun _ => Ask (Ruled q) (fun x => Ret x))
  | None => Ask (Ruled q) (fun x => Ret x)
  end.

Lemma alone_runs r q x :
  names_question r q = true ->
  exists s1, run join (rule_of [alone r (fun _ => Ret (Ok x))]) empty (asks_after_guard r q) (Ok x) s1.
Proof.
  intros N. unfold asks_after_guard. destruct (guard r) as [g|] eqn:e.
  - eexists. eapply run_tell; [unfold tell_fact; simpl; reflexivity |].
    eapply run_ask; [apply asked_ruled; [simpl; auto | apply alone_answers; auto] | constructor].
    intros g' e'. simpl in e'. rewrite e in e'. inversion e'; subst. simpl. rewrite Nat.eqb_refl. discriminate.
  - eexists. eapply run_ask; [apply asked_ruled; [simpl; auto | apply alone_answers; auto] | constructor].
    intros g' e'. simpl in e'. rewrite e in e'. discriminate.
Qed.

Theorem unconfined_changes_answers (F : feature) r k :
  own_question F (answers r) = false -> pattern_owns F (pattern_of r) = false -> own_kind F k = false ->
  (forall g, guard r = Some g -> forall q, ~ own_fact F (g q)) ->
  exists q, foreign F q /\
    (forall g, guard r = Some g -> ~ own_fact F (g q)) /\
    ~ (forall b r1 s1, run join (rule_of []) empty (asks_after_guard r q) r1 s1 <->
                       run join (rule_of [alone r b]) empty (asks_after_guard r q) r1 s1).
Proof.
  intros Qn Pn Kn Gd.
  destruct (asking (answers r) (subject_of (pattern_of r) k)) as [q [Nq Sq]].
  exists q. split; [| split; [intros g e; apply Gd; auto |]].
  - split; [rewrite Nq; auto |]. rewrite Sq. destruct (pattern_of r); simpl in *;
      try (apply Bool.orb_false_iff in Pn; destruct Pn); auto.
  - assert (Nr : names_question r q = true).
    { unfold names_question. rewrite Nq, Nat.eqb_refl, Sq, names_subject. auto. }
    intros H.
    destruct (alone_runs r q 0 Nr) as [s0 R0]. destruct (alone_runs r q 1 Nr) as [s1 R1].
    apply H in R0. apply H in R1.
    destruct (deterministic _ _ _ _ _ _ R0 _ _ R1) as [E _]. discriminate.
Qed.

End Exact.
End Features.
