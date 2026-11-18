(* What each operation of the design costs, counted in primitives.

   An implementation of the design cannot do without four primitives:
   - a look: one access to a table by a key of bounded size (a fact by
     its key, an answer or an open question by its key, the checks
     waiting on a fact, a variable of the view by its position, a slot in
     force). Whatever answers "what holds for k" accesses the store at
     least once.
   - a write: one entry written or removed (a fact, a log entry, a check
     kept or taken off, a binding, an item of a record, a pointer to a
     scope or a frame given back).
   - a compare: one item of a record against the state, or one answer
     against another (a join's result against what was held). It is the
     unit of `check_reads_every_item` (Lower.v).
   - an order: two ready items compared by stage, then by place in the
     text. Taking the least of several cannot avoid it.
   A primitive's own time (nanoseconds) is not proved; a look's O(1) is
   the expected time of a hash table, assumed.

   Each operation's count is a function of what it reads or writes. That
   it is never a function of the size of the scope, the block or the
   program is proved as an invariance: the operation gives the same on any
   two states that agree on what the count reads (`*_reads_only`). Where
   the design's text computes something by walking a list, the theorem
   shows what the walk depends on, so an index gives it at the count.

   Against the lower bounds (Lower.v, DCost.v, Sorting.v):
   - the key of a question reads each variable it uses once: the least
     (`key_cost_is_least`);
   - answering again from a record compares each item once: the least
     (`judging_cost_is_least`);
   - taking a failed body back writes once per entry it wrote: the least
     (`undo_cost_is_least`);
   - a tell: one look, one compare, at most one write, and one write per
     check it wakes (`tell_cost`); each woken check must run again;
   - a frame kept wakes the checks that wait on a fact it told: one look
     per fact told and one write per check woken (`committed_is_by_told`),
     and none for a frame inside a block, by C1;
   - taking the least ready item: about log r orders with a heap, r the
     items ready in the frame; `Sorting.v` proves no comparison of places
     does better, so this is the one count that follows what is around the
     operation, and it is forced.

   Where the text's representation costs more than the count, the README
   names it: a place compared as a path (C1's `at_or_after`, `earlier`)
   costs its length; held as a counter at a frame's entry (C1) and as a
   label in an order-maintenance structure (the order of places), it is
   one primitive. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design Lower DCost.
Import ListNotations.

Record counts := Counts { looks : nat; writes : nat; compares : nat; orders : nat }.

Definition plus (a b : counts) : counts :=
  Counts (looks a + looks b) (writes a + writes b) (compares a + compares b) (orders a + orders b).
Definition none := Counts 0 0 0 0.
Definition look := Counts 1 0 0 0.
Definition write := Counts 0 1 0 0.

Section Count.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable declare : nat -> declared.

(* ------------------------------------------------------------ readings *)

Definition reading_cost (q : question) : counts :=
  match q with
  | AtLeast _ _ | Final _ => Counts 1 0 1 0
  | Ruled _ _ => none
  | NewCell _ => write
  | _ => look
  end.

(* What a reading reads. *)
Definition agree_for (q : question) (s t : state) : Prop :=
  match q with
  | AtLeast f _ | Final f => find (facts s) (fact_code f) = find (facts t) (fact_code f)
  | Ruled _ _ => True
  | Depth => length (scope s) = length (scope t)
  | TypeAt l | ValueAt l | KnownAt l => nth_error (scope s) l = nth_error (scope t) l
  | InForce c => find (forces s) c = find (forces t) c
  | NewCell Name => hd_error (maker s) = hd_error (maker t) /\ here (place s) = here (place t)
  | NewCell Hole => outermost (maker s) = outermost (maker t) /\ block_place (place s) = block_place (place t)
  end.

(* A reading gives the same on two states that agree on what it reads. *)
Theorem reading_reads_only q s t :
  agree_for q s t -> option_map fst (reading improve final s q) = option_map fst (reading improve final t q).
Proof.
  destruct q as [f v|f|k us| |l|l|l|c|[|]]; simpl; intros A; unfold entry; auto; try rewrite A; auto.
  - destruct A as [A1 A2]. unfold cell_name. rewrite A1, A2. auto.
  - destruct A as [A1 A2]. unfold cell_name. rewrite A1, A2. auto.
Qed.

(* ------------------------------------------------------------ a tell *)

(* What a tell does: refused (None), nothing written (Some None), or the
   entry written (Some (Some u)). *)
Definition tell_effect (s : state) (f : fact) (v : nat) : option (option nat) :=
  if andb (made_inside s f) (holds_no_hole cells_of f v) then
    match find (facts s) (fact_code f) with
    | None => Some (Some v)
    | Some w => match improve (fact_code f) w v with
                | None => None
                | Some u => if Nat.eqb u w then Some None else Some (Some u)
                end
    end
  else None.

Theorem told_is_its_effect s f v :
  told improve cells_of s f v =
  match tell_effect s f v with
  | None => None
  | Some None => Some s
  | Some (Some u) => Some (State ((fact_code f, u) :: facts s) (place s) (scope s) (forces s) (open s) (waiting s) (mark s))
  end.
Proof.
  unfold told, tell_effect, tell_fact. destruct (andb _ _); auto.
  destruct (find (facts s) (fact_code f)) as [w|]; auto.
  destruct (improve (fact_code f) w v) as [u|]; auto. destruct (Nat.eqb u w); auto.
Qed.

(* C1 reads where the innermost frame began and the block of the work. *)
Lemma made_inside_reads_only s t f :
  block_place (mark s) = block_place (mark t) -> outermost (maker s) = outermost (maker t) ->
  made_inside s f = made_inside t f.
Proof. intros M O. unfold made_inside. rewrite M, O. auto. Qed.

(* A tell reads its fact's entry, the frame's start and the block, and the
   cells of its value where the fact is owned. *)
Theorem tell_reads_only s t f v :
  find (facts s) (fact_code f) = find (facts t) (fact_code f) ->
  block_place (mark s) = block_place (mark t) -> outermost (maker s) = outermost (maker t) ->
  tell_effect s f v = tell_effect t f v.
Proof.
  intros F M O. unfold tell_effect. rewrite (made_inside_reads_only s t f M O), F. auto.
Qed.

(* The checks a tell wakes are those kept on its fact: an index by fact
   gives them with one look. *)
Theorem woken_is_the_index s f c : In c (woken s f) <-> In c (waiting s) /\ on c = Some f.
Proof.
  unfold woken. rewrite filter_In. split.
  - intros [I E]. destruct (on c) as [g|] eqn:O; [| discriminate]. apply Nat.eqb_eq in E. subst. auto.
  - intros [I E]. rewrite E. split; auto. apply Nat.eqb_refl.
Qed.

(* A tell: the frame check (a look of the cell's start and an order with
   the frame's), the cells of an owned fact's value, the entry looked up,
   the join compared with what was held, the entry written where it
   grows, and the index of its checks looked at and each one taken off. *)
Definition tell_cost (s : state) (f : fact) (v : nat) : counts :=
  Counts (1 + match f with Owned _ _ => length (cells_of v) | Made _ => 0 end + 1 + 1)
         (match tell_effect s f v with Some (Some _) => 1 | _ => 0 end + length (woken s (fact_code f)))
         1 1.

(* The writes of a tell's entry: one where the fact grows, none where it
   holds already or is refused. *)
Theorem tell_writes s f v s1 :
  told improve cells_of s f v = Some s1 ->
  length (facts s1) = length (facts s) + match tell_effect s f v with Some (Some _) => 1 | _ => 0 end.
Proof.
  rewrite told_is_its_effect. destruct (tell_effect s f v) as [[u|]|]; intros E; inversion E; subst; simpl; lia.
Qed.

(* ------------------------------------------------------------ puts *)

Definition put_cost (p : put) : counts :=
  match p with Refine _ _ => Counts 1 1 0 0 | _ => write end.

(* A put reads, at most, the entry it refines. *)
Theorem put_reads_only p s t :
  (match p with Refine l _ => nth_error (scope s) l = nth_error (scope t) l | _ => True end) ->
  option_map (fun _ => tt) (enter p s) = option_map (fun _ => tt) (enter p t).
Proof.
  destruct p as [ty|ty v|l v|c v]; simpl; intros A; auto. rewrite A.
  destruct (nth_error (scope t) l) as [[ty d [k|]]|]; auto.
Qed.

(* ------------------------------------------------------------ the key *)

(* The view of a question reads exactly the variables it uses. *)
Theorem view_reads_only sc sc' us :
  (forall l, In l us -> nth_error sc l = nth_error sc' l) -> view_of sc us = view_of sc' us.
Proof.
  induction us as [|l us IH]; simpl; intros A; auto.
  rewrite (A l (or_introl eq_refl)), IH; [auto |]. intros x I. apply A. right. auto.
Qed.

Lemma view_length sc us v : view_of sc us = Some v -> length v = length us.
Proof.
  revert v. induction us as [|l us IH]; simpl; intros v E; [inversion E; auto |].
  destruct (nth_error sc l), (view_of sc us) as [w|] eqn:W; inversion E; subst. simpl. f_equal. apply IH. auto.
Qed.

(* The key: one look per variable used, to build the view, and one read
   of each binding into the key. *)
Definition key_cost (us : list nat) : counts := Counts (length us + length us) 0 0 0.

(* No sound check of whether an answer holds wherever its question stands
   reads fewer types than the question uses: the key's count is the
   least, up to the constant of reading a binding into it. *)
Theorem key_cost_is_least (value : Type) (other : value -> value) (other_differs : forall v, other v <> v)
  (us : list nat) (types : nat -> value) c :
  NoDup us -> sound nat value types us c -> says nat value c types = true ->
  length us <= length (looked_at nat value c types).
Proof.
  intros N S Y. apply NoDup_incl_length; auto. intros i I.
  apply (key_reads_every_used_variable value other other_differs us types c S Y i I).
Qed.

(* ------------------------------------------------------------ answering again from a record *)

Section Judge.
Variable item value : Type.
Hypothesis item_eq : forall a b : item, {a = b} + {a <> b}.
Hypothesis value_eq : forall a b : value, {a = b} + {a <> b}.
Variable other : value -> value.
Hypothesis other_differs : forall v, other v <> v.

(* A record: each item read and what it was. Judging compares them in
   order and stops at the first that differs. *)
Fixpoint judge (seen : list (item * value)) (t : item -> value) : bool * nat :=
  match seen with
  | [] => (true, 0)
  | (i, v) :: rest => if value_eq (t i) v then let (b, n) := judge rest t in (b, S n) else (false, 1)
  end.

Theorem judge_is_agreement seen t :
  fst (judge seen t) = true <-> forall i v, In (i, v) seen -> t i = v.
Proof.
  induction seen as [|[i v] rest IH]; simpl; [split; auto; tauto |].
  destruct (value_eq (t i) v) as [E|E].
  - destruct (judge rest t) as [b n] eqn:J. simpl in *. rewrite IH. split.
    + intros H j w [K|K]; [inversion K; subst; auto | auto].
    + intros H j w K. apply H. auto.
  - simpl. split; [discriminate |]. intros H. exfalso. apply E. apply H. auto.
Qed.

(* Where the answer is given again, judging compares every item once. *)
Theorem judge_count seen t : fst (judge seen t) = true -> snd (judge seen t) = length seen.
Proof.
  induction seen as [|[i v] rest IH]; simpl; auto.
  destruct (value_eq (t i) v); [| discriminate]. destruct (judge rest t) as [b n] eqn:J. simpl. intros B.
  f_equal. simpl in IH, B. apply IH. auto.
Qed.

(* And no sound check looks at fewer items. *)
Theorem judging_cost_is_least s (record : list item) c :
  NoDup record -> sound item value s record c -> says item value c s = true ->
  length record <= length (looked_at item value c s).
Proof.
  intros N S Y. apply NoDup_incl_length; auto. intros i I.
  apply (check_reads_every_item item value item_eq other other_differs s record c S Y i I).
Qed.
End Judge.

(* ------------------------------------------------------------ taking back *)

(* A failed body is taken back by cutting the log by what it added: one
   write per entry it wrote. *)
Theorem undo_cost s s1 :
  length (facts s) <= length (facts s1) ->
  length (facts (undo s s1)) = length (facts s) /\
  length (facts s1) - length (facts (undo s s1)) = length (facts s1) - length (facts s).
Proof.
  intros L. unfold undo. simpl. rewrite length_skipn. split; lia.
Qed.

(* An attempt. Inside work of a later stage it is a trial and opens
   nothing. Otherwise it opens a frame, which is a step: the place
   advanced and the mark put there (one write), and the checks kept
   around set aside (one write, a pointer). Taking it back, if refused,
   is `undo_cost`; keeping it is `commit_cost`. *)
Definition attempt_cost (s : state) : counts :=
  if staged declare s then none else Counts 0 2 0 0.

Theorem attempt_opens_a_step s :
  staged declare s = false ->
  place (framed s) = advance (place s) /\ mark (framed s) = advance (place s) /\ waiting (framed s) = [].
Proof. intros _. simpl. auto. Qed.

(* No way of writing a store back place by place writes less than once
   per place that changed (Lower.v); the entries a body wrote are those
   places. *)
Definition undo_cost_is_least := restoring_writes_every_change.

(* ------------------------------------------------------------ a frame kept *)

(* What a kept frame wakes, as the design states it: the checks set aside
   whose fact's answer the frame changed. *)
Theorem committed_reads_answers s s1 c :
  In c (committed declare s s1) <->
  staged declare s = false /\ In c (waiting s) /\
  exists f, on c = Some f /\ find (facts s1) f <> find (facts s) f.
Proof.
  unfold committed. destruct (staged declare s); [simpl; split; [tauto | intros [D _]; discriminate] |].
  rewrite filter_In. split.
  - intros [I E]. destruct (on c) as [f|] eqn:O; [| discriminate]. split; auto. split; auto. exists f. split; auto.
    intros F. rewrite F, Nat.eqb_refl in E. discriminate.
  - intros [_ [I [f [O D]]]]. split; auto. rewrite O.
    destruct (Nat.eqb (code (find (facts s1) f)) (code (find (facts s) f))) eqn:E; auto.
    apply Nat.eqb_eq in E. exfalso. apply D.
    destruct (find (facts s1) f), (find (facts s) f); simpl in E; congruence.
Qed.

Lemma find_app (added old : list (nat * nat)) f :
  find (added ++ old) f = match find added f with Some v => Some v | None => find old f end.
Proof.
  induction added as [|[k v] rest IH]; simpl; auto. destruct (Nat.eqb f k); auto.
Qed.

Lemma find_in (added : list (nat * nat)) f : find added f <> None -> In f (map fst added).
Proof.
  induction added as [|[k v] rest IH]; simpl; [tauto |]. destruct (Nat.eqb f k) eqn:E.
  - apply Nat.eqb_eq in E. auto.
  - intros N. right. auto.
Qed.

Lemma in_find (added : list (nat * nat)) f : In f (map fst added) -> find added f <> None.
Proof.
  induction added as [|[k v] rest IH]; simpl; [tauto |]. intros [E | I].
  - subst. rewrite Nat.eqb_refl. discriminate.
  - destruct (Nat.eqb f k); [discriminate | auto].
Qed.

(* A frame's log is what it added in front of what it found. Then a
   fact's answer changed only where the frame told it: the checks woken
   are found from the facts told, one look at each told fact's old and new
   answer, and the index of the checks on it. *)
Theorem committed_is_by_told s s1 added c :
  facts s1 = added ++ facts s ->
  In c (committed declare s s1) <->
  staged declare s = false /\ In c (waiting s) /\
  exists f, on c = Some f /\ In f (map fst added) /\ find added f <> find (facts s) f.
Proof.
  intros L. rewrite committed_reads_answers, L. split.
  - intros [S [I [f [O D]]]]. split; auto. split; auto. exists f. split; auto.
    rewrite find_app in D. destruct (find added f) as [v|] eqn:F; [| tauto].
    split; [apply find_in; rewrite F; discriminate | auto].
  - intros [S [I [f [O [T D]]]]]. split; auto. split; auto. exists f. split; auto.
    rewrite find_app. destruct (find added f) as [v|] eqn:F; auto.
    exfalso. apply (in_find added f T). auto.
Qed.

(* Where each fact the frame told holds an answer other than before, as
   the join's laws give (an entry is written only where the answer grows,
   and a semilattice does not come back down), the checks woken are
   exactly those waiting on a fact the frame told. *)
Corollary committed_is_what_was_told s s1 added c :
  facts s1 = added ++ facts s ->
  (forall f, In f (map fst added) -> find added f <> find (facts s) f) ->
  In c (committed declare s s1) <->
  staged declare s = false /\ In c (waiting s) /\ exists f, on c = Some f /\ In f (map fst added).
Proof.
  intros L G. rewrite (committed_is_by_told s s1 added c L). split.
  - intros [S [I [f [O [T _]]]]]. split; auto. split; auto. exists f. auto.
  - intros [S [I [f [O T]]]]. split; auto. split; auto. exists f. auto.
Qed.

(* A frame kept: inside a block, by C1, nothing outside waits on what it
   told, so one look (is it a block's try) and nothing more; a block's
   try: per fact told one look and one compare of its answers, and one
   write per check woken. *)
Definition commit_cost (s : state) (told woken : nat) : counts :=
  if staged declare s then look else Counts (1 + told) woken told 0.

(* ------------------------------------------------------------ choosing *)

Definition ready (c : pending) : bool := match on c with None => true | Some _ => false end.

(* The item taken reads only the ready items: those that wait on a fact
   are not in its order. *)
Theorem next_item_reads_only l : next_item declare l = next_item declare (filter ready l).
Proof.
  induction l as [|c rest IH]; simpl; auto. unfold ready at 1. destruct (on c) eqn:O; simpl; rewrite <- IH; auto.
  rewrite O. auto.
Qed.

(* Where a frame may choose reads only the checks that wait on a fact
   made outside it: a count of them, kept as checks are kept and taken,
   answers with one look. *)
Theorem waits_outside_reads_only s l :
  waits_outside s l = waits_outside s (filter (fun c => match on c with Some f => negb (made_inside s (fact_of_code f)) | None => false end) l).
Proof.
  induction l as [|c rest IH]; simpl; auto.
  destruct (on c) as [f|] eqn:O; simpl; [| auto].
  destruct (made_inside s (fact_of_code f)) eqn:M; simpl; auto. rewrite O, M. auto.
Qed.

(* A body taken back settles by the same reading: whether a check it
   kept waits on a fact made outside the frame. *)
Theorem settles_reads_only s1 o :
  settles s1 o = match o with
                 | Gives (Refused _) | Stops (Conflict _ _ _) =>
                     waits_outside s1 (filter (fun c => match on c with Some f => negb (made_inside s1 (fact_of_code f)) | None => false end) (waiting s1))
                 | _ => None
                 end.
Proof. destruct o as [[v|d]|[f| |a b p]]; simpl; auto; apply waits_outside_reads_only. Qed.

(* Settling: one look, the first check kept that waits outside, held in
   the order kept beside the count. *)
Definition settle_cost := look.

(* The fixpoint before a choice: the count of checks waiting outside and
   whether anything is ready, each one look. *)
Definition fixpoint_cost := Counts 2 0 0 0.

End Count.
