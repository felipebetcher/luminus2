(* A run of the design is a function of where it starts.

   - `deterministic`: two runs of one program from one state end with the
     same outcome at the same state. So are two askings of one question,
     two rounds, two checks and two wakings of one list.
   - `deterministic_tried`: the same of two tries of one body.
   Each rule of the design is told apart from the others that conclude
   alike by what it found (a reading, a tell, a join, what a woken check
   gave, whether a check is left kept), and waking runs a list in its
   order. This is what lets a block's effect be one thing: whatever woke
   it, a block run from a state does one thing there. *)
From Stdlib Require Import List Arith.
From Proof Require Import Design DCore.
Import ListNotations.

Section Determinism.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Local Abbreviation run := (run improve final cells_of rule declare).
Local Abbreviation tried := (tried improve final cells_of rule declare).
Local Abbreviation labels := (labels improve final cells_of rule declare).
Local Abbreviation asked := (asked improve final cells_of rule declare).
Local Abbreviation rounds := (rounds improve final cells_of rule declare).
Local Abbreviation checked := (checked improve final cells_of rule declare).
Local Abbreviation wake := (wake improve final cells_of rule declare).

Ltac same :=
  repeat match goal with
  | H : ?x = ?x |- _ => clear H
  | H : Gives _ = Gives _ |- _ => injection H as H; subst
  | H : Stops _ = Stops _ |- _ => injection H as H; subst
  | H : Ok _ = Ok _ |- _ => injection H as H; subst
  | H : Refused _ = Refused _ |- _ => injection H as H; subst
  | H : Some _ = Some _ |- _ => injection H as H; subst
  | H : (_, _) = (_, _) |- _ => injection H as H; subst
  | H : ?a = Some _, H' : ?a = Some _ |- _ => rewrite H in H'
  | H : ?a = Some _, H' : ?a = None |- _ => rewrite H in H'; discriminate
  | H : ?a = [], H' : ?a = _ :: _ |- _ => rewrite H in H'; discriminate
  | H : ?a = _ :: _, H' : ?a = _ :: _ |- _ => rewrite H in H'; injection H' as H'; subst
  | H : _ :: _ = _ :: _ |- _ => injection H as H; subst
  | H : Some _ = None |- _ => discriminate
  | H : None = Some _ |- _ => discriminate
  | H : Waits _ = Bounded |- _ => discriminate
  | H : Bounded = Waits _ |- _ => discriminate
  | H : Waits _ = Waits _ |- _ => injection H as H; subst
  | H : ?a = true, H' : ?a = false |- _ => rewrite H in H'; discriminate
  | H : ?x = 0, H' : 0 < ?x |- _ => rewrite H in H'; inversion H'
  | H : In ?c ?l, H' : ~ In ?c ?l |- _ => contradiction
  | H : waiting ?s = [], H' : blocked _ ?s = Some _ |- _ => unfold blocked in H'; rewrite H in H'; discriminate
  | H : waiting ?s = [], H' : next_item _ (waiting ?s) = Some _ |- _ => rewrite H in H'; discriminate
  | H : waits_outside ?s ?l = None, H' : next_item _ ?l = Some _, H'' : blocked _ ?s = Some _ |- _ =>
      unfold blocked in H''; rewrite H, H' in H''; discriminate
  | H : forall f, ?t <> Waits f, H' : ?t = Waits ?f |- _ => exfalso; exact (H f H')
  | H : forall f, Waits ?g <> Waits f |- _ => exfalso; exact (H g eq_refl)
  | H : forall a b p, ?t <> Conflict a b p, H' : ?t = Conflict ?a ?b ?p |- _ => exfalso; exact (H a b p H')
  | H : forall a b p, Conflict ?x ?y ?z <> Conflict a b p |- _ => exfalso; exact (H x y z eq_refl)
  | H : forall d, Gives (Refused ?e) <> Gives (Refused d) |- _ => exfalso; exact (H e eq_refl)
  | H : forall v, Gives (Ok ?x) <> Gives (Ok v) |- _ => exfalso; exact (H x eq_refl)
  | H : Conflict _ _ _ = Conflict _ _ _ |- _ => injection H as H; subst
  | H : Waits _ = Conflict _ _ _ |- _ => discriminate
  | H : Conflict _ _ _ = Waits _ |- _ => discriminate
  | H : Bounded = Conflict _ _ _ |- _ => discriminate
  | H : Conflict _ _ _ = Bounded |- _ => discriminate
  | H : ?x <> ?x |- _ => exfalso; apply H; reflexivity
  | H : reading _ _ _ (Ruled _ _) = _ |- _ => simpl in H; discriminate
  | H : refused (Refused _) = true -> ?a = None, H' : ?a = Some _ |- _ =>
      rewrite (H eq_refl) in H'; discriminate
  | H : Gives _ = Stops _ |- _ => discriminate
  | H : Stops _ = Gives _ |- _ => discriminate
  | H : Ok _ = Refused _ |- _ => discriminate
  | H : Refused _ = Ok _ |- _ => discriminate
  | H : refused (Ok _) = true |- _ => discriminate
  | IH : forall o' s', ?R o' s' -> _ = o' /\ _ = s', H : ?R _ _ |- _ =>
      let E1 := fresh in let E2 := fresh in destruct (IH _ _ H) as [E1 E2]; clear H; subst
  end.

Theorem deterministic :
  forall s p o s1, run s p o s1 -> forall o' s1', run s p o' s1' -> o = o' /\ s1 = s1'.
Proof.
  apply (run_induction improve final cells_of rule declare
    (fun s p o s1 _ => forall o' s1', run s p o' s1' -> o = o' /\ s1 = s1')
    (fun s p o s1 _ => forall o' s1', tried s p o' s1' -> o = o' /\ s1 = s1')
    (fun s o s1 _ => forall o' s1', labels s o' s1' -> o = o' /\ s1 = s1')
    (fun s q o s1 _ => forall o' s1', asked s q o' s1' -> o = o' /\ s1 = s1')
    (fun s q a o s1 _ => forall o' s1', rounds s q a o' s1' -> o = o' /\ s1 = s1')
    (fun s q us a o s1 _ => forall o' s1', checked s q us a o' s1' -> o = o' /\ s1 = s1')
    (fun s cs o s1 _ => forall o' s1', wake s cs o' s1' -> o = o' /\ s1 = s1'));
    intros; match goal with H' : _ |- _ => inversion H'; subst end; same;
    repeat match goal with H : context [match _ with _ => _ end] |- _ => progress simpl in H end; same; auto.
Qed.

Theorem deterministic_tried :
  forall s p o s1, tried s p o s1 -> forall o' s1', tried s p o' s1' -> o = o' /\ s1 = s1'.
Proof.
  apply (tried_induction improve final cells_of rule declare
    (fun s p o s1 _ => forall o' s1', run s p o' s1' -> o = o' /\ s1 = s1')
    (fun s p o s1 _ => forall o' s1', tried s p o' s1' -> o = o' /\ s1 = s1')
    (fun s o s1 _ => forall o' s1', labels s o' s1' -> o = o' /\ s1 = s1')
    (fun s q o s1 _ => forall o' s1', asked s q o' s1' -> o = o' /\ s1 = s1')
    (fun s q a o s1 _ => forall o' s1', rounds s q a o' s1' -> o = o' /\ s1 = s1')
    (fun s q us a o s1 _ => forall o' s1', checked s q us a o' s1' -> o = o' /\ s1 = s1')
    (fun s cs o s1 _ => forall o' s1', wake s cs o' s1' -> o = o' /\ s1 = s1'));
    intros; match goal with H' : _ |- _ => inversion H'; subst end; same;
    repeat match goal with H : context [match _ with _ => _ end] |- _ => progress simpl in H end; same; auto.
Qed.

End Determinism.
