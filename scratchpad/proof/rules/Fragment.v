(* Runs that keep no check: persistence, blocks and waking there.

   The fragment is a property of a run: no check it makes is kept, so
   every check is decided where it is made, and every wait is a stop.
   That is the kernel's: it gathers what it judges and judges each item
   at a fixed end, and across blocks it refuses or waits whole, never
   keeping a check. Where a language's rules make no `Check` of a
   question of a later stage and every check's question reads only facts
   final when it is made, its runs are in the fragment; as a property of
   the run it is `keeps_none`, read off where a run goes (`occurs`).

   - `lockstep`: two stores alike but for facts `D` where the second is
     at least as far up the join, a run from the first that never waits
     on a fact of `D` and, inside an attempt it opened, tells none that
     stands: the same run from the second, same outcome and same steps,
     facts alike but on `D`; or the second stops in a conflict, where the
     first told a fact of `D` that the second's join refuses.
   - `persistence_kept_none` (P-mono): in the fragment, a question that
     answers from a store answers the same from a store above it holding
     no fact of a hole made where it runs that the first lacks, ending
     above; or the second stops in a conflict.
   - `persistence_exact_kept_none` (P-exact): in the fragment, a block's
     question asked at the top, from a store and that store with facts
     other blocks own and committed: the same outcome, conflicts
     included, and the same tells.
   - `nothing_woken` (W): in the fragment, from a store with no check
     kept, every tell wakes no check and every frame commits none: there
     is no order of waking to choose.
   - `persistence_kept_none` and `persistence_exact_kept_none` are what
     conduct/'s order of blocks and the three kinds of feature rest on,
     for blocks and languages in the fragment. *)
From Stdlib Require Import List Arith.
From Proof Require Import Design DCore Persistence.
Import ListNotations.

(* What happens in a run: a question asked, read where the engine
   answers it; a fact told, and whether inside an attempt the run
   opened; a check kept. *)
Inductive event :=
  | Asked (q : question) (at_ : state)
  | Told (f : fact) (v : nat) (in_attempt : bool) (at_ : state)
  | Kept (q : nat) (at_ : state).

Section Occurs.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Local Abbreviation run := (run improve final cells_of rule declare).
Local Abbreviation tried := (tried improve final cells_of rule declare).
Local Abbreviation asked := (asked improve final cells_of rule declare).
Local Abbreviation checked := (checked improve final cells_of rule declare).
Local Abbreviation wake := (wake improve final cells_of rule declare).
Local Abbreviation told := (told improve cells_of).

(* `occurs b s p e`: e happens in the run of p from s; b says whether
   inside an attempt opened on the way. *)
Inductive occurs : bool -> state -> prog -> event -> Prop :=
  | o_ask b s q k : asked_now declare q = true -> occurs b s (Ask q k) (Asked q s)
  | o_ask_in b s q k e : asked_now declare q = true -> occurs_asked b s q e -> occurs b s (Ask q k) e
  | o_ask_after b s q k r s1 e :
      asked_now declare q = true -> asked s q (Gives r) s1 -> occurs b s1 (k r) e -> occurs b s (Ask q k) e
  | o_ask_not_yet b s q k e :
      asked_now declare q = false -> occurs b (with_place s (advance (place s))) (k (Refused not_yet)) e -> occurs b s (Ask q k) e
  | o_tell b s f v k : occurs b s (Tell f v k) (Told f v b s)
  | o_tell_wake b s f v k s1 e : told s f v = Some s1 -> occurs_wake b s1 (woken s1 (fact_code f)) e -> occurs b s (Tell f v k) e
  | o_tell_after b s f v k s1 s2 e :
      told s f v = Some s1 -> wake s1 (woken s1 (fact_code f)) (Gives (Ok 0)) s2 -> occurs b s2 k e -> occurs b s (Tell f v k) e
  | o_check_in b s q us a k e : stage (declare q) = 0 -> occurs_checked b s q us a e -> occurs b s (Check q us a k) e
  | o_check_after b s q us a k s1 e :
      stage (declare q) = 0 -> checked s q us a (Gives (Ok 0)) s1 -> occurs b s1 k e -> occurs b s (Check q us a k) e
  | o_check_later b s q us a k : 0 < stage (declare q) -> occurs b s (Check q us a k) (Kept q s)
  | o_check_later_after b s q us a k e :
      0 < stage (declare q) ->
      occurs b (keep (with_place s (advance (place s))) (Pending q a None (scope s) (forces s) (open s) us (place s))) k e ->
      occurs b s (Check q us a k) e
  | o_put_body b s p body k s0 e : enter p s = Some s0 -> occurs b s0 body e -> occurs b s (Put p body k) e
  | o_put_after b s p body k s0 r s1 e :
      enter p s = Some s0 -> run s0 body (Gives r) s1 -> occurs b (restore s s1) (k r) e -> occurs b s (Put p body k) e
  | o_put_refused b s p body k e : enter p s = None -> occurs b s (k (Refused put_refused)) e -> occurs b s (Put p body k) e
  | o_attempt_in b s body k e : occurs_tried s body e -> occurs b s (Attempt body k) e
  | o_attempt_wake b s body k v s1 e :
      tried s body (Gives (Ok v)) s1 -> occurs_wake b s1 (committed declare s s1) e -> occurs b s (Attempt body k) e
  | o_attempt_ok b s body k v s1 s2 e :
      tried s body (Gives (Ok v)) s1 -> wake s1 (committed declare s s1) (Gives (Ok 0)) s2 ->
      occurs b s2 (k (Ok v)) e -> occurs b s (Attempt body k) e
  | o_attempt_refused b s body k d s1 e :
      tried s body (Gives (Refused d)) s1 -> occurs b (undo s s1) (k (Refused d)) e -> occurs b s (Attempt body k) e
  | o_attempt_conflict b s body k x y p s1 e :
      tried s body (Stops (Conflict x y p)) s1 -> occurs b (undo s s1) (k (Refused conflicted)) e -> occurs b s (Attempt body k) e
(* Inside an attempt's body: always inside. *)
with occurs_tried : state -> prog -> event -> Prop :=
  | o_trial s body e : staged declare s = true -> occurs true s body e -> occurs_tried s body e
  | o_frame s body e : staged declare s = false -> occurs true (framed s) body e -> occurs_tried s body e
  | o_frame_labels s body v s1 e :
      staged declare s = false -> run (framed s) body (Gives (Ok v)) s1 -> occurs_labels s1 e -> occurs_tried s body e
with occurs_labels : state -> event -> Prop :=
  | o_labels_in s c e :
      waits_outside s (waiting s) = None -> next_item declare (waiting s) = Some c ->
      occurs_checked true (rescope s c) (of_question c) (of_uses c) (told_answer c) e -> occurs_labels s e
  | o_labels_after s c s1 e :
      waits_outside s (waiting s) = None -> next_item declare (waiting s) = Some c ->
      checked (rescope s c) (of_question c) (of_uses c) (told_answer c) (Gives (Ok 0)) s1 ->
      occurs_labels (back s s1) e -> occurs_labels s e
with occurs_asked : bool -> state -> question -> event -> Prop :=
  | o_asked_rounds b s q us v e :
      view_of (scope s) us = Some v -> find (open s) (key_of q v) = None ->
      occurs_rounds b (viewed s v) q (assumed (declare q)) e -> occurs_asked b s (Ruled q us) e
with occurs_rounds : bool -> state -> nat -> option nat -> event -> Prop :=
  | o_rounds_in b s q a e : occurs b (opened (key_of q (scope s)) a s) (rule q) e -> occurs_rounds b s q a e
  | o_rounds_again b s q x v s1 y e :
      run (opened (key_of q (scope s)) (Some x) s) (rule q) (Gives (Ok v)) s1 ->
      join_of (declare q) x v = Some y -> y <> x ->
      kept_inside (0 :: place s) (key_of q (scope s)) (open s) (waiting s1) = None ->
      occurs_rounds b s q (Some y) e -> occurs_rounds b s q (Some x) e
with occurs_checked : bool -> state -> nat -> list nat -> nat -> event -> Prop :=
  | o_checked_ask b s q us a : occurs_checked b s q us a (Asked (Ruled q us) s)
  | o_checked_in b s q us a e : occurs_asked b s (Ruled q us) e -> occurs_checked b s q us a e
  | o_checked_kept b s q us a f s1 : asked s (Ruled q us) (Stops (Waits f)) s1 -> occurs_checked b s q us a (Kept q s)
with occurs_wake : bool -> state -> list pending -> event -> Prop :=
  | o_wake_in b s c cs e :
      still_kept s c = true -> item_stage declare c = 0 ->
      occurs_checked b (rescope s c) (of_question c) (of_uses c) (told_answer c) e -> occurs_wake b s (c :: cs) e
  | o_wake_after b s c cs s1 e :
      still_kept s c = true -> item_stage declare c = 0 ->
      checked (rescope s c) (of_question c) (of_uses c) (told_answer c) (Gives (Ok 0)) s1 ->
      occurs_wake b (back s s1) cs e -> occurs_wake b s (c :: cs) e
  | o_wake_gone b s c cs e : still_kept s c = false -> occurs_wake b s cs e -> occurs_wake b s (c :: cs) e
  | o_wake_ready b s c cs e :
      still_kept s c = true -> 0 < item_stage declare c -> occurs_wake b (readied s c) cs e -> occurs_wake b s (c :: cs) e.

(* The fragment: the run keeps no check. *)
Definition keeps_none (s : state) (p : prog) := forall q x, ~ occurs false s p (Kept q x).

(* Two stores alike but for the facts `D`, where the second is at least
   as far up each one's join. *)
Definition alike_but (D : nat -> Prop) (s t : state) :=
  same_frame s t /\ waiting s = waiting t /\
  (forall f, ~ D f -> find (facts s) f = find (facts t) f) /\
  (forall f v, D f -> find (facts s) f = Some v -> exists w, find (facts t) f = Some w /\ up improve f v w).

(* What `lockstep` asks of the run from the first store: no read waits on
   a fact of `D`, and inside an attempt it opened no tell of a fact of
   `D` stands. *)
Definition clean (D : nat -> Prop) (s : state) (p : prog) :=
  (forall b q x f x1, occurs b s p (Asked q x) -> reading improve final x q = Some (Stops (Waits f), x1) -> ~ D f) /\
  (forall f v x x1, occurs false s p (Told f v true x) -> told x f v = Some x1 -> ~ D (fact_code f)).

Hypothesis laws : join_laws improve.
Hypothesis kept_final : final_is_kept improve final.

Definition conflict (o : outcome) := exists a b p, o = Stops (Conflict a b p).

Theorem lockstep D s t p o s1 :
  run s p o s1 -> alike_but D s t -> clean D s p ->
  exists o' t1, run t p o' t1 /\ ((o' = o /\ alike_but D s1 t1) \/
    (conflict o' /\ exists f v x x1, occurs false s p (Told f v false x) /\ told x f v = Some x1 /\ D (fact_code f))).
Admitted.

(* (P-mono) in the fragment. *)
Theorem persistence_kept_none s q us r s1 t :
  run s (Ask (Ruled q us) Ret) (Gives r) s1 -> waiting s = [] -> keeps_none s (Ask (Ruled q us) Ret) ->
  above improve s t -> fresh_for s q us t ->
  exists o t1, run t (Ask (Ruled q us) Ret) o t1 /\ ((o = Gives r /\ above improve s1 t1) \/ conflict o).
Admitted.

(* (P-exact) in the fragment. *)
Theorem persistence_exact_kept_none b s t o s1 :
  open s = [] -> waiting s = [] -> others_committed final b s t ->
  run s (Ask (Ruled b []) Ret) o s1 -> keeps_none s (Ask (Ruled b []) Ret) ->
  (match o with Gives _ | Stops (Conflict _ _ _) => True | _ => False end) ->
  exists t1, run t (Ask (Ruled b []) Ret) o t1 /\ ends_with_others s1 t t1.
Admitted.

(* (W) in the fragment: nothing is woken. *)
Theorem nothing_woken s p o s1 :
  run s p o s1 -> waiting s = [] -> keeps_none s p ->
  waiting s1 = [] /\
  (forall b f v x x1, occurs false s p (Told f v b x) -> told x f v = Some x1 -> woken x1 (fact_code f) = []).
Admitted.

End Occurs.
