(* The memory, for the fragment the kernel uses: a question asked again
   from another asker gives the same answer and the same tells.

   The fragment: no rule makes a hole (`NewCell Hole`), tells a hole's
   filling (`Tell (Made _)`) or checks (`Check`), and both askers keep no
   check. So no check is ever kept, and nothing that reads the checks kept
   (settling, waking, choosing, `kept_inside`) tells the two runs apart.

   Two askers `s` and `t` ask `Ruled q us`. They may stand at other places
   of one block and under other stacks of questions open. Where
   - the view of `us` is the same, so the key is the same, and the key is
     open alike in both stacks (absent in both, as a rule);
   - both askers are in one block, and the owned-fact test of their own
     marks (`owned_at_mark`) agrees;
   - both places have at least two steps: the ask is made inside some
     question, as a kernel block's rules are;
   - the stores agree on the record: the facts it reads or tells
     (`IFact`), the contexts in force it reads (`IForce`), and for each
     kind of question it asks, the questions of that kind open in the
     askers' stacks (`IOpen`);
   the two asks give outcomes alike but for the place a conflict names,
   and add the same entries to the log (`asked_alike`). The record holds
   neither the place nor the whole stack.

   Inside the run the two states differ only below a common part: places
   `x ++ pa` and `x ++ pb`, stacks `inner ++ oa` and `inner ++ ob`, with
   `x` and `inner` non-empty, and marks either the askers' own or
   `x' ++ pa` and `x' ++ pb` with `x'` non-empty (`related`). What a run
   reads of a place is its first step (`here`), of a stack its innermost
   key (`staged`, a name's key), the outermost key (the block) and the
   keys of the kinds it asks. A name is made at `x ++ pa` and `x ++ pb`
   with the same innermost key, so it is the same name in both: names
   give no trouble. A frame opened inside the run has a mark of at least
   three steps, so it tells no owned fact in either run.

   `answered_once_by_key` is `reuse_is_sound` (DReuse.v) over this record,
   for asking a question: every rule reads only items of the record.
   `cutoff_by_key` is `cutoff_is_sound` over it: the question's own rule
   reads only items of the record, and every question it asks is found
   again alike, which `asked_alike` gives for the rules the record
   covers. *)
From Stdlib Require Import List Arith Lia Bool.
From Stdlib Require Cantor.
From Proof Require Import Design DCore DSimulate DCutoff.
From Proof Require DReuse DOnce.
Import DReuse(item(..), inforce_of).
Import DOnce(outcome_alike_refl, outcome_alike_exact, outcome_alike_conflict, no_pending).
Import ListNotations.

(* ---------------------------------------------- places, stacks, marks *)

Lemma find_app {A} (l m : list (nat * A)) k :
  find (l ++ m) k = match find l k with Some x => Some x | None => find m k end.
Proof. induction l as [|[k' x] l IH]; simpl; auto. destruct (Nat.eqb k k'); auto. Qed.

Lemma outermost_cons h t : outermost (h :: t) <> None.
Proof. revert h. induction t as [|y t IH]; intros h; [discriminate | exact (IH y)]. Qed.

Lemma outermost_app (l m : list nat) :
  outermost (l ++ m) = match outermost m with Some x => Some x | None => outermost l end.
Proof.
  destruct m as [|y m]; [rewrite app_nil_r; destruct (outermost l); reflexivity |].
  destruct (outermost (y :: m)) as [z|] eqn:E; [| exfalso; exact (outermost_cons _ _ E)].
  rewrite <- E. clear E. induction l as [|h t IH]; [reflexivity |].
  destruct t as [|t0 t']; [reflexivity | exact IH].
Qed.

(* A place inside the run: steps of its own above the asker's place. *)
Lemma here_inside x p : x <> [] -> here (x ++ p) = here x.
Proof. destruct x; [contradiction | reflexivity]. Qed.

Lemma advance_inside x p : x <> [] -> advance (x ++ p) = advance x ++ p.
Proof. destruct x; [contradiction | reflexivity]. Qed.

Lemma advance_not_nil x : advance x <> [].
Proof. destruct x; discriminate. Qed.

Lemma length_inside_advance x p : x <> [] -> length (advance (x ++ p)) = length x + length p.
Proof. destruct x; [contradiction | simpl; rewrite length_app; reflexivity]. Qed.

(* A stack inside the run: questions of its own above the asker's. *)
Lemma find_inside {A} (inner a b : list (nat * A)) k :
  find a k = find b k -> find (inner ++ a) k = find (inner ++ b) k.
Proof. intros E. rewrite !find_app, E. reflexivity. Qed.

Lemma innermost_inside {A} (inner a b : list (nat * A)) :
  inner <> [] -> hd_error (map fst (inner ++ a)) = hd_error (map fst (inner ++ b)).
Proof. destruct inner; [contradiction | reflexivity]. Qed.

Lemma head_inside {A} (inner a b : list (nat * A)) :
  inner <> [] -> match inner ++ a with e :: _ => Some e | [] => None end =
                 match inner ++ b with e :: _ => Some e | [] => None end.
Proof. destruct inner; [contradiction | reflexivity]. Qed.

Lemma block_inside {A} (inner a b : list (nat * A)) :
  outermost (map fst a) = outermost (map fst b) ->
  outermost (map fst (inner ++ a)) = outermost (map fst (inner ++ b)).
Proof. intros E. rewrite !map_app, !outermost_app, E. reflexivity. Qed.

(* Whether a block's own fact may be told under a mark: the frame of the
   mark is the block's try (`made_inside`). *)
Definition owned_at_mark (m : list nat) : bool :=
  Nat.eqb (length (block_place m)) 1 && Nat.eqb (here (block_place m)) 1.

Lemma owned_at_long_mark m : 3 <= length m -> owned_at_mark m = false.
Proof.
  intros L. unfold owned_at_mark, block_place. rewrite length_firstn.
  destruct (Nat.eqb_spec (Nat.min (pred (length m)) (length m)) 1); [lia | reflexivity].
Qed.

(* A frame opened inside the run, above a place of two steps or more. *)
Lemma owned_at_inside_mark x p : x <> [] -> 2 <= length p -> owned_at_mark (x ++ p) = false.
Proof. intros N L. apply owned_at_long_mark. rewrite length_app. destruct x; [contradiction | simpl; lia]. Qed.

Lemma made_inside_owned s b n :
  made_inside s (Owned b n) = Nat.eqb (code (outermost (maker s))) (S b) && owned_at_mark (mark s).
Proof. unfold made_inside, owned_at_mark. rewrite andb_assoc. reflexivity. Qed.

Lemma alike_stops x o' : outcome_alike (Stops x) o' -> exists y, o' = Stops y.
Proof. destruct x as [f| |a b p], o' as [r|y]; simpl; intros H; try discriminate; eauto; destruct r; contradiction. Qed.

Lemma alike_gives r o' : outcome_alike (Gives r) o' -> o' = Gives r.
Proof. intros H. apply outcome_alike_exact; auto. intros a b p e. discriminate. Qed.

Section Memory.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Local Abbreviation run := (run improve final cells_of rule declare).
Local Abbreviation asked := (asked improve final cells_of rule declare).
Local Abbreviation rounds := (rounds improve final cells_of rule declare).

(* The fragment the kernel uses. *)
Definition fragment (st : step) : Prop :=
  match st with
  | SAsk (NewCell Hole) | STell (Made _) _ | SCheck _ _ => False
  | _ => True
  end.

Variable record : item -> Prop.

(* What a step reads, in the record. An entry of the scope is not among
   them: inside the run the scope is the view, the same in both. *)
Definition recorded (st : step) : Prop :=
  match st with
  | SAsk (AtLeast f _) | SAsk (Final f) | STell f _ => record (IFact (fact_code f))
  | SAsk (InForce c) => record (IForce c)
  | SAsk (Ruled q _) => record (IOpen q)
  | _ => True
  end.

Definition allowed (st : step) : Prop := fragment st /\ recorded st.

(* Two stores agree on the record. `IOpen q` holds the questions of kind
   `q` open in the stack. *)
Definition agrees (s t : state) :=
  (forall f, record (IFact f) -> find (facts s) f = find (facts t) f) /\
  (forall l, record (IEntry l) -> nth_error (scope s) l = nth_error (scope t) l) /\
  (forall c, record (IForce c) -> inforce_of (forces s) c = inforce_of (forces t) c) /\
  (forall k, record (IOpen (fst (Cantor.of_nat k))) -> find (open s) k = find (open t) k).

(* Two askers of the fragment: no check kept, inside some question, in one
   block, under marks alike for a block's own facts. *)
Definition askers (s t : state) :=
  waiting s = [] /\ waiting t = [] /\ 2 <= length (place s) /\ 2 <= length (place t) /\
  outermost (maker s) = outermost (maker t) /\ owned_at_mark (mark s) = owned_at_mark (mark t).

(* The same entries added to both logs. *)
Definition tells_alike (s t s1 t1 : state) := exists w, facts s1 = w ++ facts s /\ facts t1 = w ++ facts t.

Lemma tell_alike a b k v : find (facts a) k = find (facts b) k ->
  match tell_fact improve a k v, tell_fact improve b k v with
  | Some a1, Some b1 => exists e, facts a1 = e ++ facts a /\ facts b1 = e ++ facts b
  | None, None => True | _, _ => False end.
Proof.
  intros E. unfold tell_fact. rewrite E.
  destruct (find (facts b) k) as [w|]; [destruct (improve k w v) as [u|]; [destruct (Nat.eqb u w)|]|]; simpl; auto.
  - exists []. auto.
  - exists [(k, u)]. auto.
  - exists [(k, v)]. auto.
Qed.

(* ------------------------------------------------ no check is kept *)

Lemma woken_none s f : waiting s = [] -> woken s f = [].
Proof. intros W. unfold woken. rewrite W. reflexivity. Qed.

Lemma committed_none s s1 : waiting s = [] -> committed declare s s1 = [].
Proof. intros W. unfold committed. rewrite W. destruct (staged declare s); reflexivity. Qed.

Hypothesis rules_fragment : forall q, only fragment (rule q).

Ltac none_cases :=
  intros;
  repeat match goal with
  | O : only _ ?p |- _ =>
      lazymatch p with
      | Ret _ => clear O
      | Ask _ _ => inversion O; subst; clear O
      | Tell _ _ _ => inversion O; subst; clear O
      | Check _ _ _ _ => inversion O; subst; clear O
      | Put _ _ _ => inversion O; subst; clear O
      | Attempt _ _ => inversion O; subst; clear O
      end
  end;
  repeat match goal with F : fragment _ |- _ => (cbn [fragment] in F; contradiction) || clear F end;
  try exact I;
  try (match goal with e : told _ _ _ _ _ = Some _ |- _ =>
         destruct (tell_frame improve _ _ _ _ (told_tell improve cells_of _ _ _ _ e)) as [_ [? _]] end);
  try (match goal with e : enter _ _ = Some _ |- _ => destruct (enter_open _ _ _ e) as [_ [_ [_ [? _]]]] end);
  try (match goal with e : reading _ _ _ ?qq = Some _ |- _ => destruct qq; simpl in e; inversion e; subst; simpl; auto; fail end);
  try (match goal with |- context [refused ?r] => destruct (refused r) end);
  try (match goal with H : _ :: _ = [] |- _ => discriminate H end);
  try (match goal with N : next_item _ (waiting ?x) = Some _, W : waiting ?x = [] |- _ => rewrite W in N; discriminate N end);
  unfold restore, undo, opened, closed, back, keep, framed, rejoined, viewed, with_place, readied, rescope in *; simpl in *;
  repeat match goal with E : waiting ?x = waiting ?y, W : waiting ?y = [] |- _ => rewrite W in E end;
  eauto using woken_none, committed_none.

(* In the fragment, a run from a store with no check kept keeps none. *)
Lemma asked_keeps_none : forall a q o a1, asked a q o a1 -> waiting a = [] -> waiting a1 = [].
Proof.
  apply (asked_induction improve final cells_of rule declare
    (fun s p o s1 _ => only fragment p -> waiting s = [] -> waiting s1 = [])
    (fun s p o s1 _ => only fragment p -> waiting s = [] -> waiting s1 = [])
    (fun s o s1 _ => waiting s = [] -> waiting s1 = [])
    (fun s q o s1 _ => waiting s = [] -> waiting s1 = [])
    (fun s q a o s1 _ => waiting s = [] -> waiting s1 = [])
    (fun s q us a o s1 _ => True)
    (fun s cs o s1 _ => cs = [] -> waiting s = [] -> waiting s1 = [])); none_cases.
Qed.

(* A question asked: one step on, under the frame it was asked in. *)
Lemma asked_shape a qq o a1 : asked a qq o a1 -> forall q us, qq = Ruled q us ->
  frame_same a a1 /\ place a1 = advance (place a).
Proof.
  intros H. destruct H; intros q' us' Eq;
    try (match goal with E : reading _ _ _ _ = _ |- _ => subst; simpl in E; discriminate end);
    try (unfold frame_same, with_place; simpl; auto; fail).
  all: match goal with Hr : Design.rounds _ _ _ _ _ _ _ _ _ _ |- _ =>
         destruct (extent_rounds improve final cells_of rule declare _ _ _ _ _ Hr) as [S1 [X1 [M1 _]]] end.
  all: try destruct (refused r).
  all: unfold frame_same, undo, closed, viewed in *; simpl in *; repeat split; congruence.
Qed.
End Memory.

(* ------------------------------------------------- inside the run *)

Section Run.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
Variable record : item -> Prop.

Local Abbreviation run := (run improve final cells_of rule declare).
Local Abbreviation asked := (asked improve final cells_of rule declare).
Local Abbreviation rounds := (rounds improve final cells_of rule declare).
Local Abbreviation allowed := (allowed record).

(* The two askers. *)
Variables s0 t0 : state.
Hypothesis facts0 : forall f, record (IFact f) -> find (facts s0) f = find (facts t0) f.
Hypothesis forces0 : forall c, record (IForce c) -> inforce_of (forces s0) c = inforce_of (forces t0) c.
Hypothesis open0 : forall k, record (IOpen (fst (Cantor.of_nat k))) -> find (open s0) k = find (open t0) k.
Hypothesis waiting_s0 : waiting s0 = [].
Hypothesis waiting_t0 : waiting t0 = [].
Hypothesis long_s0 : 2 <= length (place s0).
Hypothesis long_t0 : 2 <= length (place t0).
Hypothesis block0 : outermost (maker s0) = outermost (maker t0).
Hypothesis mark0 : owned_at_mark (mark s0) = owned_at_mark (mark t0).

(* The places, stacks and marks of the two runs, over the askers'. *)
Definition places_inside (p p' : list nat) := exists x, x <> [] /\ p = x ++ place s0 /\ p' = x ++ place t0.
Definition stacks_inside (o o' : list (nat * option nat)) :=
  exists inner, inner <> [] /\ o = inner ++ open s0 /\ o' = inner ++ open t0.
Definition marks_inside (m m' : list nat) := (m = mark s0 /\ m' = mark t0) \/ places_inside m m'.

Lemma places_here p p' : places_inside p p' -> here p = here p'.
Proof. intros [x [N [-> ->]]]. rewrite !here_inside; auto. Qed.

Lemma places_advance p p' : places_inside p p' -> places_inside (advance p) (advance p').
Proof. intros [x [N [-> ->]]]. exists (advance x). rewrite !advance_inside; auto using advance_not_nil. Qed.

Lemma places_inner p p' : places_inside p p' -> places_inside (0 :: p) (0 :: p').
Proof. intros [x [N [-> ->]]]. exists (0 :: x). split; [discriminate | auto]. Qed.

Lemma places_start : places_inside (0 :: place s0) (0 :: place t0).
Proof. exists [0]. split; [discriminate | auto]. Qed.

Lemma stacks_find o o' k : stacks_inside o o' -> record (IOpen (fst (Cantor.of_nat k))) -> find o k = find o' k.
Proof. intros [i [N [-> ->]]] R. apply find_inside, open0, R. Qed.

Lemma stacks_innermost o o' : stacks_inside o o' -> hd_error (map fst o) = hd_error (map fst o').
Proof. intros [i [N [-> ->]]]. apply innermost_inside; auto. Qed.

Lemma stacks_head o o' : stacks_inside o o' ->
  match o with e :: _ => Some e | [] => None end = match o' with e :: _ => Some e | [] => None end.
Proof. intros [i [N [-> ->]]]. apply head_inside; auto. Qed.

Lemma stacks_block o o' : stacks_inside o o' -> outermost (map fst o) = outermost (map fst o').
Proof. intros [i [N [-> ->]]]. apply block_inside. exact block0. Qed.

Lemma stacks_push o o' e : stacks_inside o o' -> stacks_inside (e :: o) (e :: o').
Proof. intros [i [N [-> ->]]]. exists (e :: i). split; [discriminate | auto]. Qed.

Lemma stacks_start e : stacks_inside (e :: open s0) (e :: open t0).
Proof. exists [e]. split; [discriminate | auto]. Qed.

Lemma marks_owned m m' : marks_inside m m' -> owned_at_mark m = owned_at_mark m'.
Proof.
  intros [[-> ->] | [x [N [-> ->]]]]; [exact mark0 |].
  rewrite !owned_at_inside_mark; auto.
Qed.

(* A frame's mark is a place of the run. *)
Lemma marks_framed p p' : places_inside p p' -> marks_inside (advance p) (advance p').
Proof. intros P. right. apply places_advance, P. Qed.

Record related (a b : state) : Prop := Related {
  waiting_a : waiting a = [];
  waiting_b : waiting b = [];
  told_alike : tells_alike s0 t0 a b;
  place_inside : places_inside (place a) (place b);
  scope_same : scope a = scope b;
  forces_agree : forall c, record (IForce c) -> inforce_of (forces a) c = inforce_of (forces b) c;
  open_inside : stacks_inside (open a) (open b);
  mark_inside : marks_inside (mark a) (mark b) }.

Lemma related_facts a b f : related a b -> record (IFact f) -> find (facts a) f = find (facts b) f.
Proof.
  intros [_ _ [w [Ea Eb]] _ _ _ _ _] R. rewrite Ea, Eb, !find_app, (facts0 f R). reflexivity.
Qed.

Lemma related_made_inside a b bl n : related a b -> made_inside a (Owned bl n) = made_inside b (Owned bl n).
Proof.
  intros A. rewrite !made_inside_owned. unfold maker.
  rewrite (stacks_block _ _ (open_inside _ _ A)), (marks_owned _ _ (mark_inside _ _ A)). reflexivity.
Qed.

Lemma related_start k x v :
  related (opened k x (viewed s0 v)) (opened k x (viewed t0 v)).
Proof.
  constructor; simpl; auto.
  - exists []. auto.
  - apply places_start.
  - apply stacks_start.
  - left. auto.
Qed.

(* What a simulation over `related` asks of each step. *)
Lemma related_conflict a b x y : related a b ->
  outcome_alike (Stops (Conflict x y (place a))) (Stops (Conflict x y (place b))).
Proof. intros _. simpl. auto. Qed.

Lemma code_inforce x c : match find x c with Some o => code o | None => 0 end = code (inforce_of x c).
Proof. unfold inforce_of. destruct (find x c); reflexivity. Qed.

Lemma related_reading a b q o a1 :
  related a b -> allowed (SAsk q) -> reading improve final a q = Some (o, a1) ->
  exists b1, reading improve final b q = Some (o, b1) /\ related a1 b1.
Proof.
  intros A [Fr P] e. pose proof A as [Wa Wb Tl Pl Sc Fx Op Mk].
  destruct q as [f v | f | qq us | | l | l | l | c | [|]]; unfold reading in e; inversion e; subst; clear e;
    cbn [recorded fragment] in P, Fr; try contradiction.
  - exists b. unfold reading. rewrite (related_facts _ _ _ A P). auto.
  - exists b. unfold reading. rewrite (related_facts _ _ _ A P). auto.
  - exists b. unfold reading. rewrite Sc. auto.
  - exists b. unfold reading, entry. rewrite Sc. auto.
  - exists b. unfold reading, entry. rewrite Sc. auto.
  - exists b. unfold reading, entry. rewrite Sc. auto.
  - exists b. unfold reading. rewrite !code_inforce, (Fx c P). auto.
  - exists (with_place b (advance (place b))). unfold reading, cell_name, maker.
    rewrite (stacks_innermost _ _ Op), (places_here _ _ Pl). split; [reflexivity |].
    constructor; simpl; auto. apply places_advance, Pl.
Qed.

Lemma related_told a b f v :
  related a b -> allowed (STell f v) ->
  match told improve cells_of a f v, told improve cells_of b f v with
  | Some a1, Some b1 => related a1 b1 | None, None => True | _, _ => False end.
Proof.
  intros A [Fr P]. destruct f as [bl n | n]; [| contradiction]. cbn [recorded] in P.
  unfold told. rewrite (related_made_inside _ _ bl n A).
  destruct (made_inside b (Owned bl n) && holds_no_hole cells_of (Owned bl n) v)%bool; [| exact I].
  pose proof (tell_alike improve a b (fact_code (Owned bl n)) v (related_facts _ _ _ A P)) as T.
  destruct (tell_fact improve a _ v) as [a1|] eqn:ea, (tell_fact improve b _ v) as [b1|] eqn:eb; try contradiction; auto.
  destruct T as [e [Ea Eb]].
  destruct (tell_frame improve a _ v a1 ea) as [[S1 [X1 [O1 M1]]] [W1 P1]],
    (tell_frame improve b _ v b1 eb) as [[S2 [X2 [O2 M2]]] [W2 P2]].
  destruct A as [Wa Wb [w [Fa Fb]] Pl Sc Fx Op Mk].
  constructor; rewrite ?W1, ?W2, ?P1, ?P2, ?S1, ?S2, ?O1, ?O2, ?M1, ?M2; auto.
  - exists (e ++ w). rewrite Ea, Eb, Fa, Fb, !app_assoc. auto.
  - rewrite X1, X2. exact Fx.
Qed.

Lemma related_enter a b p :
  related a b -> allowed (SPut p) ->
  match enter p a, enter p b with Some a1, Some b1 => related a1 b1 | None, None => True | _, _ => False end.
Proof.
  intros A _. destruct A as [Wa Wb Tl Pl Sc Fx Op Mk].
  destruct p as [ty | ty vl | l vl | c vl]; simpl.
  - constructor; simpl; auto. rewrite Sc. auto.
  - constructor; simpl; auto. rewrite Sc. auto.
  - rewrite Sc. destruct (nth_error (scope b) l) as [[ty d [|]]|]; auto. constructor; simpl; auto.
  - constructor; simpl; auto. intros c' R. unfold inforce_of. simpl.
    destruct (Nat.eqb c' c); [reflexivity | apply Fx; auto].
Qed.

Lemma related_restore a b a1 b1 : related a b -> related a1 b1 -> related (restore a a1) (restore b b1).
Proof. intros [] []. constructor; simpl; auto. Qed.

Lemma related_back a b a1 b1 : related a b -> related a1 b1 -> related (back a a1) (back b b1).
Proof. intros [] []. constructor; simpl; auto. Qed.

Lemma related_undo a b a1 b1 : related a b -> related a1 b1 ->
  related (with_place a (place a1)) (with_place b (place b1)).
Proof. intros [] []. constructor; simpl; auto. Qed.

Lemma related_view a b q us : related a b -> allowed (SAsk (Ruled q us)) -> view_of (scope a) us = view_of (scope b) us.
Proof. intros A _. rewrite (scope_same _ _ A). reflexivity. Qed.

Lemma related_viewed a b v : related a b -> related (viewed a v) (viewed b v).
Proof. intros []. constructor; simpl; auto. Qed.

Lemma key_kind q v : fst (Cantor.of_nat (key_of q v)) = q.
Proof. unfold key_of. rewrite Cantor.cancel_of_to. reflexivity. Qed.

Lemma related_open a b q us v : related a b -> allowed (SAsk (Ruled q us)) -> view_of (scope a) us = Some v ->
  find (open a) (key_of q v) = find (open b) (key_of q v).
Proof. intros A [_ P] _. apply stacks_find; [exact (open_inside _ _ A) |]. rewrite key_kind. exact P. Qed.

Lemma related_opened a b k x : related a b -> scope a = scope b -> related (opened k x a) (opened k x b).
Proof. intros [] _. constructor; simpl; auto using places_inner, stacks_push. Qed.

Lemma related_closed a b a1 b1 : related a b -> related a1 b1 -> related (closed a a1) (closed b b1).
Proof. intros [] []. constructor; simpl; auto using places_advance. Qed.

Lemma related_keep a b q us x f :
  related a b -> allowed (SCheck q us) ->
  related (keep (with_place a (advance (place a))) (Pending q x f (scope a) (forces a) (open a) us (place a)))
    (keep (with_place b (advance (place b))) (Pending q x f (scope b) (forces b) (open b) us (place b))).
Proof. intros _ [[] _]. Qed.

Lemma related_kept_inside a b a1 b1 k : related a b -> related a1 b1 ->
  kept_inside (0 :: place a) k (open a) (waiting a1) = kept_inside (0 :: place b) k (open b) (waiting b1).
Proof. intros _ A1. rewrite (waiting_a _ _ A1), (waiting_b _ _ A1). reflexivity. Qed.

Lemma related_woken a b f : related a b -> Forall2 no_pending (woken a f) (woken b f).
Proof. intros A. rewrite !woken_none by (apply A). constructor. Qed.

Lemma related_waiting a b : related a b -> Forall2 no_pending (waiting a) (waiting b).
Proof. intros A. rewrite (waiting_a _ _ A), (waiting_b _ _ A). constructor. Qed.

Lemma related_still_kept a b c c' : related a b -> no_pending c c' -> still_kept a c = still_kept b c'.
Proof. intros _ []. Qed.

Lemma related_rescope a b c c' : related a b -> no_pending c c' ->
  related (rescope a c) (rescope b c') /\ of_question c' = of_question c /\ told_answer c' = told_answer c /\
  of_uses c' = of_uses c /\ allowed (SCheck (of_question c) (of_uses c)).
Proof. intros _ []. Qed.

Lemma related_readied a b c c' : related a b -> no_pending c c' -> related (readied a c) (readied b c').
Proof. intros _ []. Qed.

Lemma related_staged a b : related a b -> staged declare a = staged declare b.
Proof.
  intros A. unfold staged. pose proof (stacks_head _ _ (open_inside _ _ A)) as E.
  destruct (open a) as [|[k x] l], (open b) as [|[k' x'] l']; inversion E; reflexivity.
Qed.

Lemma related_framed a b : related a b -> related (framed a) (framed b).
Proof. intros []. constructor; simpl; auto using places_advance, marks_framed. Qed.

Lemma related_rejoined a b a1 b1 : related a b -> related a1 b1 -> related (rejoined a a1) (rejoined b b1).
Proof. intros [] []. constructor; simpl; auto. Qed.

Lemma related_committed a b a1 b1 : related a b -> related a1 b1 ->
  Forall2 no_pending (committed declare a a1) (committed declare b b1).
Proof. intros A _. rewrite !committed_none by (apply A). constructor. Qed.

Lemma related_blocked a b : related a b -> blocked declare a = blocked declare b.
Proof. intros A. unfold blocked. rewrite (waiting_a _ _ A), (waiting_b _ _ A). reflexivity. Qed.

Lemma related_waits_outside a b : related a b -> waits_outside a (waiting a) = waits_outside b (waiting b).
Proof. intros A. rewrite (waiting_a _ _ A), (waiting_b _ _ A). reflexivity. Qed.

Lemma related_next a b : related a b ->
  match next_item declare (waiting a), next_item declare (waiting b) with
  | Some c, Some c' => no_pending c c' | None, None => True | _, _ => False end.
Proof. intros A. rewrite (waiting_a _ _ A), (waiting_b _ _ A). exact I. Qed.

Lemma related_check_asks q us : allowed (SCheck q us) -> allowed (SAsk (Ruled q us)).
Proof. intros [[] _]. Qed.

(* A state of the run, seen as an asker. *)
Lemma related_askers a b : related a b -> agrees record a b /\ askers a b.
Proof.
  intros A. pose proof A as [Wa Wb Tl [x [N [Pa Pb]]] Sc Fx Op Mk].
  split; [split; [| split; [| split]] |].
  - intros f R. apply (related_facts _ _ _ A R).
  - intros l _. rewrite Sc. reflexivity.
  - exact Fx.
  - intros k R. apply stacks_find; auto.
  - unfold askers, maker. rewrite Pa, Pb, !length_app, (stacks_block _ _ Op), (marks_owned _ _ Mk).
    destruct x; [contradiction |]. simpl. repeat split; auto; lia.
Qed.

(* The rule of a question, run alike from related states. *)
Definition rule_alike q := forall a b o a1, related a b -> run a (rule q) o a1 ->
  exists o' b1, run b (rule q) o' b1 /\ outcome_alike o o' /\ related a1 b1.

Lemma rounds_alike q v (S : rule_alike q) : forall x o s1, rounds (viewed s0 v) q x o s1 ->
  exists o' t1, rounds (viewed t0 v) q x o' t1 /\ outcome_alike o o' /\ related s1 t1.
Proof.
  intros x o s1 H. remember (viewed s0 v) as sv eqn:Esv. revert Esv S.
  induction H as [s q' a r s1 Hr M | s q' x' v' s1 y o s2 Hr J N K H2 IH | s q' x' v' s1 y c Hr J N K | s q' a t s1 Hr];
    intros Esv S; subst.
  - destruct (S _ _ _ _ (related_start (key_of q' v) a v) Hr) as [o' [t1 [Ht [Al Rel]]]].
    rewrite (alike_gives _ _ Al) in Ht.
    exists (Gives r), t1. split; [apply rounds_found; [exact Ht | exact M] | split; [apply outcome_alike_refl | exact Rel]].
  - destruct (S _ _ _ _ (related_start (key_of q' v) (Some x') v) Hr) as [o1 [t1 [Ht [Al Rel]]]].
    rewrite (alike_gives _ _ Al) in Ht.
    destruct (IH eq_refl S) as [o' [t2 [Ht2 [Al2 Rel2]]]].
    exists o', t2. split; [| auto]. eapply rounds_again; [exact Ht | exact J | exact N | | exact Ht2].
    rewrite (waiting_b _ _ Rel). reflexivity.
  - destruct (S _ _ _ _ (related_start (key_of q' v) (Some x') v) Hr) as [o1 [t1 [Ht [Al Rel]]]].
    rewrite (waiting_a _ _ Rel) in K. discriminate.
  - destruct (S _ _ _ _ (related_start (key_of q' v) a v) Hr) as [o' [t1 [Ht [Al Rel]]]].
    destruct (alike_stops _ _ Al) as [y E]. subst.
    exists (Stops y), t1. split; [apply rounds_stops; exact Ht | auto].
Qed.

Lemma asked_from q us (S : rule_alike q) :
  view_of (scope s0) us = view_of (scope t0) us ->
  (forall v, view_of (scope s0) us = Some v -> find (open s0) (key_of q v) = find (open t0) (key_of q v)) ->
  forall s qq o s1, asked s qq o s1 -> s = s0 -> qq = Ruled q us ->
  exists o' t1, asked t0 (Ruled q us) o' t1 /\ outcome_alike o o' /\ tells_alike s0 t0 s1 t1.
Proof.
  intros V K s qq o s1 H. destruct H as [s qq o s1 e | s q' us' v r s1 Vs n Hr Ks | s q' us' v d s1 c Vs n Hr Kc
    | s q' us' v t s1 Vs n Hr | s q' us' v a Vs e | s q' us' v Vs e | s q' us' Vs]; intros Es Eq; subst s;
    [subst qq; simpl in e; discriminate | ..]; inversion Eq; subst q' us'.
  - rewrite V in Vs. pose proof (K v (eq_trans V Vs)) as Kv. rewrite n in Kv. symmetry in Kv. rewrite <- V in Vs.
    destruct (rounds_alike q v S _ _ _ Hr) as [o' [t1 [Ht [Al Rel]]]]. rewrite (alike_gives _ _ Al) in Ht.
    exists (Gives (match r with Ok w => if passes (declare q) w then Ok w else Refused not_passed | _ => r end)),
      (if refused r then undo t0 (closed t0 t1) else closed t0 t1).
    split; [eapply asked_ruled; [rewrite <- V; exact Vs | exact Kv | exact Ht | intros _; rewrite (waiting_b _ _ Rel); reflexivity] |].
    split; [apply outcome_alike_refl |]. destruct (refused r).
    + rewrite (undo_closed_rounds improve final cells_of rule declare _ _ _ _ _ _ Hr),
        (undo_closed_rounds improve final cells_of rule declare _ _ _ _ _ _ Ht). exists []. auto.
    + exact (told_alike _ _ Rel).
  - destruct (rounds_alike q v S _ _ _ Hr) as [o' [t1 [Ht [Al Rel]]]].
    rewrite (waiting_a _ _ Rel) in Kc. discriminate.
  - pose proof (K v Vs) as Kv. rewrite n in Kv. symmetry in Kv.
    destruct (rounds_alike q v S _ _ _ Hr) as [o' [t1 [Ht [Al Rel]]]].
    destruct (alike_stops _ _ Al) as [y E]. subst.
    exists (Stops y), (undo t0 (closed t0 t1)). split; [eapply asked_ruled_stops; [rewrite <- V; exact Vs | exact Kv | exact Ht] |].
    split; [exact Al |].
    rewrite (undo_closed_rounds improve final cells_of rule declare _ _ _ _ _ _ Hr),
      (undo_closed_rounds improve final cells_of rule declare _ _ _ _ _ _ Ht). exists []. auto.
  - pose proof (K v Vs) as Kv. rewrite e in Kv. symmetry in Kv.
    exists (Gives (Ok a)), (with_place t0 (advance (place t0))).
    split; [eapply asked_cycle; [rewrite <- V; exact Vs | exact Kv] | split; [apply outcome_alike_refl | exists []; auto]].
  - pose proof (K v Vs) as Kv. rewrite e in Kv. symmetry in Kv.
    exists (Gives (Refused asks_itself)), (with_place t0 (advance (place t0))).
    split; [eapply asked_cycle_refused; [rewrite <- V; exact Vs | exact Kv] | split; [apply outcome_alike_refl | exists []; auto]].
  - exists (Gives (Refused no_entry)), (with_place t0 (advance (place t0))).
    split; [apply asked_no_view; rewrite <- V; exact Vs | split; [apply outcome_alike_refl | exists []; auto]].
Qed.

(* Every rule in the record: the rule runs alike (`simulate`). *)
Lemma rule_alike_recorded (rules_recorded : forall q, only allowed (rule q)) q : rule_alike q.
Proof.
  intros a b o a1 A H.
  exact (simulate improve final cells_of rule declare allowed rules_recorded related no_pending outcome_alike
    outcome_alike_refl outcome_alike_exact outcome_alike_conflict related_conflict related_reading related_told
    related_enter related_restore related_back related_undo related_view related_viewed related_open related_opened
    related_closed related_keep related_kept_inside related_woken related_waiting related_still_kept related_rescope
    related_readied related_staged related_framed related_rejoined related_committed related_blocked
    related_waits_outside related_next related_check_asks a (rule q) o a1 H (rules_recorded q) b A).
Qed.

(* Each question asked again alike, as `asked_alike` concludes. *)
Definition found_alike :=
  forall a b q us o a1, agrees record a b -> askers a b ->
    view_of (scope a) us = view_of (scope b) us ->
    (forall v, view_of (scope a) us = Some v -> find (open a) (key_of q v) = find (open b) (key_of q v)) ->
    asked a (Ruled q us) o a1 -> exists o' b1, asked b (Ruled q us) o' b1 /\ outcome_alike o o' /\ tells_alike a b a1 b1.

(* The rule's own steps in the record, every question it asks found
   again: the rule runs alike (`simulate_found`). *)
Lemma rule_alike_found (rules_fragment : forall q, only fragment (rule q)) (Found : found_alike)
  q (own : only allowed (rule q)) : rule_alike q.
Proof.
  intros a b o a1 A H.
  assert (Again : forall a b q us o a1, related a b -> allowed (SAsk (Ruled q us)) -> asked a (Ruled q us) o a1 ->
    exists o' b1, asked b (Ruled q us) o' b1 /\ outcome_alike o o' /\ related a1 b1).
  { clear a b o a1 A H. intros a b q' us o a1 A P Ha.
    destruct (related_askers _ _ A) as [Ag As].
    destruct (Found a b q' us o a1 Ag As (related_view _ _ _ _ A P) (fun v Vs => related_open _ _ _ _ v A P Vs) Ha)
      as [o' [b1 [Hb [Al [e [Ea Eb]]]]]].
    exists o', b1. split; [exact Hb | split; [exact Al |]].
    destruct (asked_shape improve final cells_of rule declare _ _ _ _ Ha q' us eq_refl) as [[S1 [X1 [O1 M1]]] P1],
      (asked_shape improve final cells_of rule declare _ _ _ _ Hb q' us eq_refl) as [[S2 [X2 [O2 M2]]] P2].
    pose proof (asked_keeps_none improve final cells_of rule declare rules_fragment _ _ _ _ Ha (waiting_a _ _ A)) as W1.
    pose proof (asked_keeps_none improve final cells_of rule declare rules_fragment _ _ _ _ Hb (waiting_b _ _ A)) as W2.
    destruct A as [Wa Wb [w [Fa Fb]] Pl Sc Fx Op Mk].
    constructor; rewrite ?P1, ?P2, ?S1, ?S2, ?X1, ?X2, ?O1, ?O2, ?M1, ?M2; auto using places_advance.
    exists (e ++ w). rewrite Ea, Eb, Fa, Fb, !app_assoc. auto. }
  exact (simulate_found improve final cells_of rule declare allowed related no_pending outcome_alike
    outcome_alike_refl outcome_alike_exact outcome_alike_conflict related_conflict related_reading related_told
    related_enter related_restore related_back related_undo related_view related_open
    related_closed related_keep related_woken related_waiting related_still_kept related_rescope
    related_readied related_staged related_framed related_rejoined related_committed related_blocked
    related_waits_outside related_next related_check_asks Again a (rule q) o a1 H own b A).
Qed.
End Run.

(* ------------------------------------------------------ the theorems *)

Section Theorems.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
Variable record : item -> Prop.

Local Abbreviation run := (run improve final cells_of rule declare).
Local Abbreviation asked := (asked improve final cells_of rule declare).
Local Abbreviation allowed := (allowed record).

Lemma asked_with s t q us (S : rule_alike improve final cells_of rule declare record s t q) o s1 :
  agrees record s t -> askers s t ->
  view_of (scope s) us = view_of (scope t) us ->
  (forall v, view_of (scope s) us = Some v -> find (open s) (key_of q v) = find (open t) (key_of q v)) ->
  asked s (Ruled q us) o s1 ->
  exists o' t1, asked t (Ruled q us) o' t1 /\ outcome_alike o o' /\ tells_alike s t s1 t1.
Proof.
  intros [Ff [_ [Fx Fo]]] [Ws [Wt [Ls [Lt [B M]]]]] V K H.
  eapply (asked_from improve final cells_of rule declare record s t); eauto.
Qed.

(* The memory's theorem: a question asked again from another asker, under
   another stack and at another place of the same block, gives the same
   answer, or a conflict but for its place, and the same tells. *)
Theorem asked_alike s t q us o s1 :
  (forall q, only allowed (rule q)) ->
  agrees record s t -> askers s t ->
  view_of (scope s) us = view_of (scope t) us ->
  (forall v, view_of (scope s) us = Some v -> find (open s) (key_of q v) = find (open t) (key_of q v)) ->
  asked s (Ruled q us) o s1 ->
  exists o' t1, asked t (Ruled q us) o' t1 /\ outcome_alike o o' /\ tells_alike s t s1 t1.
Proof.
  intros Ru A As. pose proof A as [Ff [_ [Fx Fo]]]. pose proof As as [Ws [Wt [Ls [Lt [B M]]]]].
  apply asked_with; auto.
  eapply (rule_alike_recorded improve final cells_of rule declare record s t); eauto.
Qed.

(* The whole program `Ask (Ruled q us) Ret`, from what its ask gives. *)
Lemma ask_ret s t q us o s1 :
  (forall o s1, asked s (Ruled q us) o s1 ->
     exists o' t1, asked t (Ruled q us) o' t1 /\ outcome_alike o o' /\ tells_alike s t s1 t1) ->
  run s (Ask (Ruled q us) Ret) o s1 ->
  exists o' t1, run t (Ask (Ruled q us) Ret) o' t1 /\ outcome_alike o o' /\ tells_alike s t s1 t1.
Proof.
  intros A H. inversion H; subst.
  - match goal with R : Design.run _ _ _ _ _ _ (Ret _) _ _ |- _ => inversion R; subst end.
    match goal with Ha : Design.asked _ _ _ _ _ _ _ _ _ |- _ => destruct (A _ _ Ha) as [o' [t1 [Ht [Al Tl]]]] end.
    rewrite (alike_gives _ _ Al) in Ht.
    eexists _, t1. split; [eapply run_ask; [eauto | exact Ht | constructor] | split; [apply outcome_alike_refl | exact Tl]].
  - match goal with Ha : Design.asked _ _ _ _ _ _ _ _ _ |- _ => destruct (A _ _ Ha) as [o' [t1 [Ht [Al Tl]]]] end.
    destruct (alike_stops _ _ Al) as [y E]. subst.
    exists (Stops y), t1. split; [eapply run_ask_stops; eauto | auto].
  - match goal with R : Design.run _ _ _ _ _ _ (Ret _) _ _ |- _ => inversion R; subst end.
    exists (Gives (Refused not_yet)), (with_place t (advance (place t))).
    split; [apply run_ask_not_yet; [auto | constructor] | split; [apply outcome_alike_refl | exists []; auto]].
Qed.

Lemma view_recorded s t us : agrees record s t -> Forall (fun l => record (IEntry l)) us ->
  view_of (scope s) us = view_of (scope t) us.
Proof.
  intros [_ [Fe _]] L. apply DReuse.view_agrees. rewrite Forall_forall in L. intros l I. apply Fe, L, I.
Qed.

Lemma key_recorded s t q us : agrees record s t -> record (IOpen q) ->
  forall v, view_of (scope s) us = Some v -> find (open s) (key_of q v) = find (open t) (key_of q v).
Proof. intros [_ [_ [_ Fo]]] R v _. apply Fo. rewrite key_kind. exact R. Qed.

(* `reuse_is_sound` over this record, for asking a question: where every
   rule reads only items of the record, a question asked again from an
   asker that agrees with the record gives what it gave. *)
Theorem answered_once_by_key s t q us o s1 :
  (forall q, only allowed (rule q)) ->
  record (IOpen q) -> Forall (fun l => record (IEntry l)) us ->
  agrees record s t -> askers s t ->
  run s (Ask (Ruled q us) Ret) o s1 ->
  exists o' t1, run t (Ask (Ruled q us) Ret) o' t1 /\ outcome_alike o o' /\ tells_alike s t s1 t1.
Proof.
  intros Ru Rq Ru' A As. apply ask_ret. intros o0 s2 H.
  apply asked_alike; auto using view_recorded. apply (key_recorded _ _ _ _ A Rq).
Qed.

(* `cutoff_is_sound` over this record, for asking a question: the
   question's own rule reads only items of the record, and every question
   it asks is found again alike; nothing is asked of what those rules
   read, only that they keep to the fragment. *)
Theorem cutoff_by_key s t q us o s1 :
  (forall q, only fragment (rule q)) -> only allowed (rule q) ->
  found_alike improve final cells_of rule declare record ->
  record (IOpen q) -> Forall (fun l => record (IEntry l)) us ->
  agrees record s t -> askers s t ->
  run s (Ask (Ruled q us) Ret) o s1 ->
  exists o' t1, run t (Ask (Ruled q us) Ret) o' t1 /\ outcome_alike o o' /\ tells_alike s t s1 t1.
Proof.
  intros Rf Own Found Rq Ru' A As. apply ask_ret. intros o0 s2 H.
  pose proof A as [Ff [_ [Fx Fo]]]. pose proof As as [Ws [Wt [Ls [Lt [B M]]]]].
  apply asked_with; auto using view_recorded; [| apply (key_recorded _ _ _ _ A Rq)].
  eapply (rule_alike_found improve final cells_of rule declare record s t); eauto.
Qed.

(* `asked_alike` gives what `cutoff_by_key` asks of the inner questions,
   where every rule reads only items of the record. *)
Lemma found_from_recorded : (forall q, only allowed (rule q)) -> found_alike improve final cells_of rule declare record.
Proof. intros Ru a b q us o a1 A As V K H. exact (asked_alike a b q us o a1 Ru A As V K H). Qed.
End Theorems.
