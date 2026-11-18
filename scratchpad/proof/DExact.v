(* Exactness of the design's two readings of a fact.

   - `at_least_is_needed`: without `AtLeast` (and with no tell, whose
     refusal could show a value), no program tells apart a store where a
     fact is not told from one where it holds an answer that is not final:
     every `Final` waits on both, and a guard, a `Final` read, too. `AtLeast` goes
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
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Definition no_at_least_no_tell (st : step) :=
  match st with SAsk (AtLeast _ _) | STell _ _ => False | _ => True end.

(* The two stores: in one a fact is not told, in the other it holds an
   answer that is not final; all else alike. *)
Definition unfinished (s t : state) :=
  (forall f, find (facts s) f = find (facts t) f \/
             (find (facts s) f = None /\ exists w, find (facts t) f = Some w /\ final f w = false)) /\
  place s = place t /\ scope s = scope t /\ forces s = forces t /\ open s = open t /\ waiting s = waiting t /\
  mark s = mark t.

Ltac us := split; [|split; [|split; [|split; [|split; [|split]]]]].
Ltac un A := let Ff := fresh "Ff" in let Fc := fresh "Fc" in let Fs := fresh "Fs" in let Fx := fresh "Fx" in
  let Fo := fresh "Fo" in let Fw := fresh "Fw" in let Fm := fresh "Fm" in destruct A as [Ff [Fc [Fs [Fx [Fo [Fw Fm]]]]]].

Theorem at_least_is_needed s p o s1 t :
  (forall q, only no_at_least_no_tell (rule q)) -> only no_at_least_no_tell p ->
  unfinished s t -> run improve final cells_of rule declare s p o s1 ->
  exists t1, run improve final cells_of rule declare t p o t1.
Proof.
  intros Ru O U H.
  (* With no tell, the facts are those of the two stores throughout. *)
  set (R := fun a b => unfinished a b /\ facts a = facts s /\ facts b = facts t).
  destruct (simulate improve final cells_of rule declare no_at_least_no_tell Ru R eq eq
    (fun o => eq_refl) (fun o o' e _ => eq_sym e) (fun a b p o' e => ex_intro _ p (eq_sym e))) with (s := s) (p := p) (o := o) (s1 := s1) (t := t)
    as [o' [t1 [H1 [E _]]]]; subst; eauto; unfold R in *.
  - intros a b x y [Ab _]. un Ab. rewrite Fc. reflexivity.
  - intros a b q o0 a1 [Un [Fa Fb]] P e. pose proof Un as Un'. un Un.
    destruct q; simpl in P; try contradiction; simpl in e; try discriminate; inversion e; subst; clear e.
    { exists b. split; [| auto]. simpl. f_equal. f_equal.
      destruct (Ff (fact_code f)) as [E|[N [w [E F]]]]; rewrite ?E, ?N; auto. rewrite F. auto. }
    all: unfold entry, maker; rewrite ?Fc, ?Fs, ?Fx, ?Fo; eexists; (split; [reflexivity |]); unfold with_place; simpl;
         (split; [us; simpl; auto | auto]).
  - intros a b f0 v _ P. contradiction.
  - intros a b p0 [Un [Fa Fb]] _. un Un. destruct p0; simpl; rewrite ?Fs;
      [| | destruct (nth_error (scope b) level) as [[? ? []]|] |]; auto;
      unfold with_scope; simpl; (split; [us; simpl; auto; congruence | auto]).
  - intros a b a1 b1 [Ab [Fa Fb]] [Ab1 [Fa1 Fb1]]. un Ab. un Ab1. unfold restore. simpl. split; [us; simpl; auto | auto].
  - intros a b a1 b1 [Ab [Fa Fb]] [Ab1 [Fa1 Fb1]]. un Ab. un Ab1. unfold back. simpl. split; [us; simpl; auto | auto].
  - intros a b a1 b1 [Ab [Fa Fb]] [Ab1 [Fa1 Fb1]]. un Ab. un Ab1. unfold with_place. simpl. split; [us; simpl; auto | auto].
  - intros a b q us0 [Ab _] _. un Ab. rewrite Fs. auto.
  - intros a b v [Ab [Fa Fb]]. un Ab. unfold viewed. simpl. split; [us; simpl; auto | auto].
  - intros a b q us0 v [Ab _] _ _. un Ab. rewrite Fo. auto.
  - intros a b k x [Ab [Fa Fb]] _. un Ab. unfold opened. simpl. split; [us; simpl; auto; congruence | auto].
  - intros a b a1 b1 [Ab [Fa Fb]] [Ab1 [Fa1 Fb1]]. un Ab. un Ab1. unfold closed. simpl. split; [us; simpl; auto; congruence | auto].
  - intros a b q us0 x f [Ab [Fa Fb]] _. un Ab. unfold keep, with_place. simpl. rewrite Fs, Fx, Fo, Fc.
    split; [us; simpl; auto; congruence | auto].
  - intros a b a1 b1 k [Ab _] [Ab1 _]. un Ab. un Ab1. rewrite Fc, Fo, Fw0. auto.
  - intros a b f [Ab _]. un Ab. unfold woken. rewrite Fw. apply Forall2_same.
  - intros a b [Ab _]. un Ab. rewrite Fw. apply Forall2_same.
  - intros a b c c' [Ab _] E. subst. un Ab. unfold still_kept. rewrite Fw. auto.
  - intros a b c c' [Ab [Fa Fb]] E. subst. un Ab.
    split; [| split; [auto | split; [auto | split; [auto | simpl; auto]]]].
    unfold rescope. simpl. rewrite Fw. split; [us; simpl; auto | auto].
  - intros a b c c' [Ab [Fa Fb]] E. subst. un Ab. unfold readied. simpl. rewrite Fw. split; [us; simpl; auto | auto].
  - intros a b [Ab _]. un Ab. unfold staged. rewrite Fo. auto.
  - intros a b [Ab [Fa Fb]]. un Ab. unfold framed. simpl. split; [us; simpl; auto; congruence | auto].
  - intros a b a1 b1 [Ab [Fa Fb]] [Ab1 [Fa1 Fb1]]. un Ab. un Ab1. unfold rejoined. simpl. split; [us; simpl; auto; congruence | auto].
  - intros a b a1 b1 [Ab [Fa Fb]] [Ab1 [Fa1 Fb1]]. un Ab. un Ab1.
    unfold committed, staged. rewrite Fo, Fw, Fa, Fb, Fa1, Fb1.
    assert (Z : forall X l, filter (fun c => match on c with
                   | Some f => negb (Nat.eqb (code (find X f)) (code (find X f))) | None => false end) l = [])
      by (intros X l; induction l as [|c l IH]; simpl; auto; destruct (on c); [rewrite Nat.eqb_refl |]; auto).
    rewrite (Z (facts s)), (Z (facts t)). destruct (open b) as [|[k ?] ?]; [| destruct (0 <? stage_of_key declare k)]; constructor.
  - intros a b [Ab _]. pose proof Ab as Ab'. un Ab. unfold blocked.
    assert (W : forall l, waits_outside a l = waits_outside b l)
      by (induction l as [|c l IH]; simpl; auto; destruct (on c); auto; unfold made_inside, maker; rewrite Fo, Fm, IH; auto).
    rewrite W, Fw. auto.
  - intros a b [Ab _]. un Ab.
    assert (W : forall l, waits_outside a l = waits_outside b l)
      by (induction l as [|c l IH]; simpl; auto; destruct (on c); auto; unfold made_inside, maker; rewrite Fo, Fm, IH; auto).
    rewrite W, Fw. auto.
  - intros a b [Ab _]. un Ab. rewrite Fw. destruct (next_item declare (waiting b)); auto.
  - auto.
Qed.

(* `AtLeast` does tell them apart: it waits where the fact is not told,
   and goes on where it holds the answer. *)
Theorem at_least_sees_it f w :
  let s := State [] [0] [] [] [] [] [] in let t := State [(fact_code f, w)] [0] [] [] [] [] [] in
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
