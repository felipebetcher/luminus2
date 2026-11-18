(* The choice of rule over the design, and a feature is an extension.

   Design.v leaves `rule` abstract: the program that answers a question.
   Here it is made from a listing of features, once (`rule_of`). Under
   `One` the rules that name the question are tried by rank (precision,
   then a guarded rule above an unguarded one, Listing.v): a guard reads
   a fact's final answer, or asks a question of stage 0, so it waits
   until it can answer, and only a "no" by its test passes to the next
   rule; where none is left the question is refused (Guarded.v). Under `Every` the engine runs every rule that
   names the question (`every`): a veto as a check of a question its
   feature owns, a contribution checked with the join's unit and then
   asked and joined, as Design.v says; a rule whose guard says "no" gives
   what `skip` gives. Listing.v and Wakes.v are why this is free of order.

   - `one_never_ambiguous_design`: where the build refuses two rules with
     one key, at most one rule of each rank names a question.
   - `one_listing_free_design`: under `One`, two orders of a listing give
     one rule.
   - `more_precise_is_chosen`: a more precise rule is tried first.
   - `extension_design`: a run of the language without a feature, whose
     program and whose rules ask and check only questions the feature
     names no rule for, is a run of the language with it, to the same
     outcome and state; `extension_design_back` is the converse.
   - `confined_leaves`: a confined feature names no rule for a question
     it does not own (Features.v). *)
From Stdlib Require Import List Arith Bool Lia Permutation.
From Proof Require Import Laws Design DCore DSimulate Reached Lists.
Import ListNotations.

Section Rules.
Variable name_of : nat -> nat.
Variable shape_of : nat -> nat * nat.
Variable declare : nat -> declared.
(* How the engine runs the rules of an `Every` question: as checks; and
   what a rule whose guard says "no" gives there. *)
Variable every : nat -> list prog -> prog.
Variable skip : nat -> prog.

(* A guard reads a fact's final answer, or asks a question of stage 0,
   and says yes or no of what it got by the feature's own test. *)
Inductive guard_by :=
  | ByFact (h : nat -> fact) (yes : nat -> bool)
  | ByQuestion (k : nat -> nat) (us : nat -> list nat) (yes : nat -> bool).
Definition guard_ask (g : guard_by) (q : nat) : question :=
  match g with ByFact h _ => Final (h q) | ByQuestion k us _ => Ruled (k q) (us q) end.
Definition guard_yes (g : guard_by) : nat -> bool :=
  match g with ByFact _ yes => yes | ByQuestion _ _ yes => yes end.

Record drule := DRule { answers : nat; pattern_of : Laws.pattern; guard : option guard_by; body : nat -> prog }.

Definition names_question (r : drule) (q : nat) : bool :=
  Nat.eqb (answers r) (name_of q) && names (pattern_of r) (shape_of q).

Definition rank (r : drule) : nat :=
  2 * precision (pattern_of r) + match guard r with Some _ => 1 | None => 0 end.

Definition by_rank (l : list drule) := flat_map (fun n => filter (fun r => Nat.eqb (rank r) n) l) [7; 6; 5; 4; 3; 2; 1; 0].

(* A rule for `q`, or where its guard says "no", `next`; a guard that is
   refused refuses the question. *)
Definition guarded (r : drule) (q : nat) (next : prog) : prog :=
  match guard r with
  | None => body r q
  | Some g => Ask (guard_ask g q) (fun v => match v with
                                            | Ok w => if guard_yes g w then body r q else next
                                            | Refused d => Ret (Refused d)
                                            end)
  end.

Fixpoint chain (l : list drule) (q : nat) : prog :=
  match l with [] => Ret (Refused 0) | r :: rest => guarded r q (chain rest q) end.

Definition rule_of (l : list drule) (q : nat) : prog :=
  match law_of (declare q) with
  | One => chain (by_rank (filter (fun r => names_question r q) l)) q
  | Every => every q (map (fun r => guarded r q (skip q)) (filter (fun r => names_question r q) l))
  end.

(* ------------------------------------------------------------- laws *)

(* What the build compares of two rules of `One`: the question, the
   pattern, and whether it is guarded. *)
Definition key (r : drule) := (answers r, pattern_of r, match guard r with Some _ => true | None => false end).

Lemma rank_parts r1 r2 :
  rank r1 = rank r2 ->
  precision (pattern_of r1) = precision (pattern_of r2) /\
  (match guard r1 with Some _ => true | None => false end) = (match guard r2 with Some _ => true | None => false end).
Proof. unfold rank. destruct (guard r1), (guard r2); intros; split; auto; lia. Qed.

(* Where the build refuses two rules with one key, at most one rule of
   each rank names a question. *)
Theorem one_never_ambiguous_design l q n :
  NoDup (map key (filter (fun r => names_question r q) l)) ->
  length (filter (fun r => Nat.eqb (rank r) n) (filter (fun r => names_question r q) l)) <= 1.
Proof.
  intros D. apply (one_key key).
  - apply nodup_map_filter. auto.
  - intros x y Ix Iy. apply filter_In in Ix, Iy. destruct Ix as [Ix Rx], Iy as [Iy Ry].
    apply Nat.eqb_eq in Rx, Ry. destruct (rank_parts x y) as [P G]; [congruence |].
    apply filter_In in Ix, Iy. destruct Ix as [_ Sx], Iy as [_ Sy].
    unfold names_question in Sx, Sy.
    apply andb_true_iff in Sx, Sy. destruct Sx as [Ex Nx], Sy as [Ey Ny]. apply Nat.eqb_eq in Ex, Ey.
    unfold key. rewrite G, (same_precision_same_pattern _ _ _ Nx Ny P). congruence.
Qed.

(* Under `One`, two orders of a listing give one rule. *)
Theorem one_listing_free_design l l' q :
  Permutation l l' -> NoDup (map key (filter (fun r => names_question r q) l)) ->
  law_of (declare q) = One -> rule_of l q = rule_of l' q.
Proof.
  intros P D L. unfold rule_of. rewrite L.
  replace (by_rank (filter (fun r => names_question r q) l')) with (by_rank (filter (fun r => names_question r q) l)); [reflexivity |].
  unfold by_rank. induction [7; 6; 5; 4; 3; 2; 1; 0] as [|n ns IH]; simpl; auto. f_equal; auto.
  apply short_permutation; [| apply one_never_ambiguous_design; auto].
  apply perm_filter. apply perm_filter. auto.
Qed.

Lemma rank_at_most r : rank r <= 7.
Proof. unfold rank. destruct (pattern_of r), (guard r); simpl; lia. Qed.

(* A more precise rule is tried before a less precise one, in either
   order of listing: a rule that checks what it answers is passed over by
   a rule a feature adds for a narrower pattern, so what every answer
   must pass is the question's own (`passes`, Design.v), not a rule's. *)
Theorem more_precise_is_chosen r1 r2 q :
  names_question r1 q = true -> names_question r2 q = true -> rank r1 < rank r2 -> law_of (declare q) = One ->
  rule_of [r1; r2] q = chain [r2; r1] q /\ rule_of [r2; r1] q = chain [r2; r1] q.
Proof.
  intros S1 S2 Lt L. unfold rule_of. rewrite L. cbn [filter]. rewrite S1, S2.
  pose proof (rank_at_most r2) as B. unfold by_rank. cbn [flat_map filter app].
  destruct (rank r2) as [|[|[|[|[|[|[|[|k]]]]]]]]; try lia;
    destruct (rank r1) as [|[|[|[|[|[|[|[|j]]]]]]]]; try lia; split; reflexivity.
Qed.

(* ----------------------------------------------------------- features *)

Record dfeature := DFeature {
  own_kind : nat -> bool;
  own_question : nat -> bool;
  rules : list drule;
}.

(* A feature leaves a question alone where none of its rules names it. A
   rule guarded by a fact of its own does not: its guard is a read, which
   waits until the fact is final. *)
Definition leaves (F : dfeature) (q : nat) := forall r, In r (rules F) -> names_question r q = false.

Lemma filter_none (l : list drule) q : (forall r, In r l -> names_question r q = false) ->
  filter (fun r => names_question r q) l = [].
Proof.
  induction l as [|r l IH]; simpl; auto. intros N. rewrite (N r (or_introl eq_refl)). apply IH. auto.
Qed.

Lemma dispatch_equal L F q : leaves F q -> rule_of (L ++ rules F) q = rule_of L q.
Proof. intros Lv. unfold rule_of. rewrite filter_app, (filter_none _ q Lv), app_nil_r. auto. Qed.

(* A feature is confined where each of its rules answers a question it
   owns or names a kind it owns. *)
Definition pattern_owns (F : dfeature) (p : pattern) : bool :=
  match p with
  | Both a b => own_kind F a || own_kind F b
  | Left a => own_kind F a
  | Right b => own_kind F b
  | Any => false
  end.

Definition confined (F : dfeature) :=
  forall r, In r (rules F) -> own_question F (answers r) = true \/ pattern_owns F (pattern_of r) = true.

Definition foreign (F : dfeature) (q : nat) :=
  own_question F (name_of q) = false /\
  own_kind F (fst (shape_of q)) = false /\ own_kind F (snd (shape_of q)) = false.

Lemma confined_leaves F q : confined F -> foreign F q -> leaves F q.
Proof.
  intros C [Qn [K1 K2]] r I. destruct (names_question r q) eqn:N; auto. exfalso.
  unfold names_question in N. apply andb_true_iff in N. destruct N as [E N].
  apply Nat.eqb_eq in E. destruct (C r I) as [O|O].
  - rewrite E in O. congruence.
  - destruct (shape_of q) as [x y]. simpl in *.
    destruct (pattern_of r); simpl in *;
      [apply andb_true_iff in N; destruct N as [Na Nb]; apply Nat.eqb_eq in Na, Nb; subst; rewrite K1, K2 in O
      | apply Nat.eqb_eq in N; subst; rewrite K1 in O
      | apply Nat.eqb_eq in N; subst; rewrite K2 in O
      | ]; discriminate.
Qed.

(* --------------------------------------------- a feature is an extension *)

Section Extension.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variables (L : list drule) (F : dfeature).

(* What a run of the base may do: ask and check only questions the
   feature leaves alone. *)
Definition base_step (st : step) : Prop :=
  match st with SAsk (Ruled q _) => leaves F q | SCheck q _ => leaves F q | _ => True end.

Hypothesis base_rules : forall q, leaves F q -> only base_step (rule_of L q).

(* A run of the language without the feature is a run of the language
   with it. *)
Theorem extension_design s p o s1 :
  only base_step p -> all_reachable (leaves F) (waiting s) ->
  run improve final cells_of (rule_of L) declare s p o s1 ->
  run improve final cells_of (rule_of (L ++ rules F)) declare s p o s1.
Proof.
  intros O A R.
  refine (proj1 (runs_agree_design improve final cells_of (rule_of L) (rule_of (L ++ rules F)) declare (leaves F) base_step
    _ base_rules (fun q us B => B) (fun q us B => B) s p o s1 R O A)).
  intros q Lv. symmetry. apply dispatch_equal. auto.
Qed.

(* And a run of the language with it, under the same conditions, is a
   run of the language without it. *)
Theorem extension_design_back s p o s1 :
  only base_step p -> all_reachable (leaves F) (waiting s) ->
  run improve final cells_of (rule_of (L ++ rules F)) declare s p o s1 ->
  run improve final cells_of (rule_of L) declare s p o s1.
Proof.
  intros O A R.
  refine (proj1 (runs_agree_design improve final cells_of (rule_of (L ++ rules F)) (rule_of L) declare (leaves F) base_step
    _ _ (fun q us B => B) (fun q us B => B) s p o s1 R O A)).
  - intros q Lv. apply dispatch_equal. auto.
  - intros q Lv. rewrite dispatch_equal; auto.
Qed.

End Extension.
End Rules.
