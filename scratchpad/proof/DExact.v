(* Exactness of the design's two readings of a fact.

   - `at_least_is_needed`: without `AtLeast` (and with no tell, whose
     refusal could show a value), no program tells apart a store where a
     fact is not told from one where it holds an answer that is not final:
     every `Final` waits on both, and a guard sees neither. `AtLeast` goes
     on in the second and waits in the first.
   - `only_final_gives_values`: of the readings, only `Final` gives a rule
     a fact's answer: every other reading gives the same on two stores
     that differ only in their facts' answers, where it gives one. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore DSimulate DCoverage.
Import ListNotations.

Section Exact.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable rule : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.
Hypothesis rule_ext : forall g g' q, (forall f, g f = g' f) -> rule g q = rule g' q.

Definition no_at_least_no_tell (st : step) :=
  match st with SAsk (AtLeast _ _) | STell _ _ => False | _ => True end.

(* The two stores: in one a fact is not told, in the other it holds an
   answer that is not final; all else alike. *)
Definition unfinished (s t : state) :=
  (forall f, find (facts s) f = find (facts t) f \/
             (find (facts s) f = None /\ exists w, find (facts t) f = Some w /\ final f w = false)) /\
  place s = place t /\ scope s = scope t /\ forces s = forces t /\ open s = open t /\ waiting s = waiting t.

Ltac us := split; [|split; [|split; [|split; [|split]]]].

Theorem at_least_is_needed s p o s1 t :
  (forall g q, only no_at_least_no_tell (rule g q)) -> only no_at_least_no_tell p ->
  unfinished s t -> run improve final rule declare s p o s1 ->
  exists t1, run improve final rule declare t p o t1.
Proof.
  intros Ru O U H.
  destruct (simulate improve final rule declare no_at_least_no_tell Ru unfinished eq) with (s := s) (p := p) (o := o) (s1 := s1) (t := t)
    as [t1 [H1 _]]; eauto.
  - intros a b q o0 a1 Un P e. pose proof Un as [Ff [Fc [Fs [Fx [Fo Fw]]]]].
    destruct q; simpl in P; try contradiction; simpl in e; try discriminate; inversion e; subst; clear e.
    { exists b. split; [| auto]. simpl. f_equal. f_equal.
      destruct (Ff (fact_code f)) as [E|[N [w [E F]]]]; rewrite ?E, ?N; auto. rewrite F. auto. }
    all: unfold entry, maker; rewrite ?Fc, ?Fs, ?Fx, ?Fo; eexists; (split; [reflexivity |]); unfold with_place; us; simpl; auto.
  - intros a b f v _ P. contradiction.
  - intros a b f0 v _ P. set (f := fact_code f0) in *. contradiction.
  - intros a b p0 [Ff [Fc [Fs [Fx [Fo Fw]]]]] _. destruct p0; simpl; rewrite ?Fs;
      [| | destruct (nth_error (scope b) level) as [[? ? []]|] |]; auto;
      unfold with_scope; us; simpl; auto; congruence.
  - intros a b a1 b1 [Ff [Fc [Fs [Fx [Fo Fw]]]]] [Ff' [Fc' [Fs' [Fx' [Fo' Fw']]]]]. unfold restore. us; simpl; auto.
  - intros a b a1 b1 [Ff [Fc [Fs [Fx [Fo Fw]]]]] [Ff' [Fc' [Fs' [Fx' [Fo' Fw']]]]]. unfold back. us; simpl; auto.
  - intros a b a1 b1 [Ff [Fc [Fs [Fx [Fo Fw]]]]] [Ff' [Fc' [Fs' [Fx' [Fo' Fw']]]]]. unfold with_place. us; simpl; auto.
  - intros a b q us [_ [_ [Fs _]]] _. rewrite Fs. auto.
  - intros a b v [Ff [Fc [Fs [Fx [Fo Fw]]]]]. unfold viewed. us; simpl; auto.
  - intros a b q us v [_ [_ [_ [_ [Fo _]]]]] _ _. rewrite Fo. auto.
  - intros a b k x [Ff [Fc [Fs [Fx [Fo Fw]]]]] _. unfold opened. us; simpl; auto; congruence.
  - intros a b a1 b1 [Ff [Fc [Fs [Fx [Fo Fw]]]]] [Ff' [Fc' [Fs' [Fx' [Fo' Fw']]]]]. unfold closed. us; simpl; auto; congruence.
  - intros a b q0 Ar. apply rule_ext. pose proof Ar as [Ff _]. intros f. unfold sealed_facts. destruct (Ff f) as [E|[N [w [E F]]]]; rewrite ?E, ?N; auto. rewrite F. auto.
  - intros a b q us x f [Ff [Fc [Fs [Fx [Fo Fw]]]]] _. unfold keep, with_place. rewrite Fs, Fx. us; simpl; auto; congruence.
  - intros a b a1 b1 k [_ [_ [_ [_ [Fo _]]]]] [_ [_ [_ [_ [_ Fw']]]]]. rewrite Fo, Fw'.
    destruct (kept_inside k (open b) (waiting b1)); auto.
  - intros a b f [_ [_ [_ [Fx [_ Fw]]]]]. unfold woken. rewrite Fw. apply Forall2_same.
  - intros a b [_ [_ [_ [_ [_ Fw]]]]]. rewrite Fw. apply Forall2_same.
  - intros a b c c' [Ff [Fc [Fs [Fx [Fo Fw]]]]] E. subst.
    split; [| split; [auto | split; [auto | split; [auto | simpl; auto]]]].
    unfold rescope. rewrite Fw. us; simpl; auto.
  - intros a b [Ff [Fc [Fs [Fx [Fo Fw]]]]]. unfold set_aside. us; simpl; auto.
  - intros a b a1 b1 [Ff [Fc [Fs [Fx [Fo Fw]]]]] [Ff' [Fc' [Fs' [Fx' [Fo' Fw']]]]]. unfold rejoined. us; simpl; auto; congruence.
  - intros c c' E. subst. auto.
Qed.

(* `AtLeast` does tell them apart: it waits where the fact is not told,
   and goes on where it holds the answer. *)
Theorem at_least_sees_it f w :
  let s := State [] [0] [] [] [] [] in let t := State [(fact_code f, w)] [0] [] [] [] [] in
  improve (fact_code f) w w = Some w ->
  reading improve final s (AtLeast f w) = Some (Stops (Waits (fact_code f)), s) /\
  reading improve final t (AtLeast f w) = Some (Gives (Ok 0), t).
Proof.
  intros s t J. unfold reading, at_least. simpl. rewrite Nat.eqb_refl, J, Nat.eqb_refl. auto.
Qed.

(* Only `Final` gives a fact's answer. *)
Theorem only_final_gives_values s t q o o' s1 t1 :
  (match q with Final _ => False | _ => True end) ->
  place s = place t -> scope s = scope t -> forces s = forces t -> open s = open t ->
  reading improve final s q = Some (Gives o, s1) -> reading improve final t q = Some (Gives o', t1) -> o = o'.
Proof.
  intros N C S X O E1 E2. destruct q; simpl in *; try contradiction; try discriminate.
  - destruct (find (facts s) (fact_code f)); [destruct (at_least improve (fact_code f) v n)|]; inversion E1;
      destruct (find (facts t) (fact_code f)); [destruct (at_least improve (fact_code f) v n0)|]; inversion E2; auto.
  - inversion E1; inversion E2; subst. rewrite S. auto.
  - inversion E1; inversion E2; subst. unfold entry. rewrite S. auto.
  - inversion E1; inversion E2; subst. unfold entry. rewrite S. auto.
  - inversion E1; inversion E2; subst. unfold entry. rewrite S. auto.
  - inversion E1; inversion E2; subst. rewrite X. auto.
  - inversion E1; inversion E2; subst. unfold maker. rewrite C, O. auto.
Qed.

End Exact.
