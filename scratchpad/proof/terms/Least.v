(* What a kind must say is least: its outline, its parts each with the
   number of variables it stands under, and the part a use computes on.

   A kind is seen by the engine only through its signature: the outline
   compared for equality, `slots` and `used`. An operation that sees a
   kind only so is one that commutes with every renaming of outlines that
   keeps the signature (`eval_renamed`, `scoped_renamed`). Here:

   - `slots_are_forced`: two kinds that differ only in how many variables
     one part stands under are told apart by the scope of a term, which
     the engine must compute (to keep the value of a closed term, to check
     what fills a cell, for the key). So no operation that sees a kind
     without that number can compute the scope (`scope_needs_slots`).
   - `used_is_forced`: two kinds that differ only in whether a step reads
     the head of a part need two outcomes when compared with an empty
     cell in that part: wait for the cell, where filling it lets the use
     step (a refusal would be overturned by the fill), or refuse at once,
     where no fill makes them alike (a wait would hold back the other way
     of an attempt). An outcome that sees a kind without `used` gives
     both one outcome; the outcome derived from `used` (`verdict`) gives
     each its own.
   - `eval_renamed`, `scoped_renamed`: nothing more is needed. Evaluation
     and the scope commute with any renaming that keeps the slots, so they
     read nothing of a kind but its signature. `Terms.v` derives every
     other operation from the same signature.
   - `deep_is_shallow`: a pattern of any depth is a test of the head and,
     for each part, the same question about that part: patterns of depth
     one suffice where a rule may ask about a part.

   How far it holds: over every operation that sees a kind only through
   what the engine is given of it. That the engine is given nothing but
   `map` is the design's choice of grain; within it, each of the three
   things `map` says is forced, and nothing more is read. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Terms.
Import ListNotations.
Set Warnings "-register-all".

Section Least.
Variable outline : Type.
Variable outline_eq : forall a b : outline, {a = b} + {a <> b}.

(* ------------------------------------------------------------ renaming *)

Fixpoint rename (f : outline -> outline) (t : term outline) : term outline :=
  match t with
  | Var i => Var i
  | Hole c a => Hole c (map (rename f) a)
  | Node o ps => Node (f o) (map (rename f) ps)
  end.

Fixpoint vrename (f : outline -> outline) (v : value outline) : value outline :=
  match v with
  | Free l => Free l
  | Empty c vs => Empty c (map (vrename f) vs)
  | VNode o ps => VNode (f o) (map (vrename f) ps)
  | Clo k env t => Clo k (map (vrename f) env) (rename f t)
  end.

Definition swap (o1 o2 o : outline) : outline :=
  if outline_eq o o1 then o2 else if outline_eq o o2 then o1 else o.

(* ------------------------------------------------------------ nothing more is needed *)

Section Sufficient.
Variable slots : outline -> list nat.
Variable f : outline -> outline.
Hypothesis keeps : forall o, slots (f o) = slots o.

Lemma along_map_l {X A B} (g : nat -> A -> B) (h : X -> A) xs bs :
  along g (map h xs) bs = along (fun b x => g b (h x)) xs bs.
Proof. revert bs. induction xs; intros; simpl; f_equal; auto. Qed.

Theorem eval_renamed env t :
  eval slots (map (vrename f) env) (rename f t) = vrename f (eval slots env t).
Proof.
  revert env. induction t as [i|h a IH|o ps IH] using term_ind'; intros env; simpl.
  - change (@Empty outline 0 []) with (vrename f (Empty 0 [])). apply map_nth.
  - f_equal. rewrite !map_map. apply map_ext_forall. eapply Forall_impl; [| exact IH]. simpl. auto.
  - f_equal. rewrite keeps, along_map_l, map_along. apply along_ext_free.
    rewrite Forall_forall in IH. apply Forall_forall. intros p I b.
    destruct b; simpl; auto.
Qed.

Theorem scoped_renamed t : forall n, scoped slots n (rename f t) <-> scoped slots n t.
Proof.
  induction t as [i|h a IH|o ps IH] using term_ind'; intros n; simpl; try tauto.
  { rewrite map_map. induction a as [|x a IHa]; simpl; [tauto |]. inversion IH; subst.
    rewrite (H1 n), IHa by auto. tauto. }
  rewrite keeps, along_map_l. generalize (slots o) as bs. intros bs.
  revert bs. induction ps as [|p ps IHp]; intros bs; simpl; [tauto |].
  inversion IH; subst. rewrite (H1 (n + hd 0 bs)), IHp by auto. tauto.
Qed.
End Sufficient.

(* ------------------------------------------------------------ the number of variables of each part *)

(* Parts before the one at `i` that mention nothing, then a variable. *)
Definition probe (o : outline) (i m : nat) : term outline := Node o (repeat (Hole 0 []) i ++ [Var m]).

Lemma scoped_probe slots o i m : scoped slots 0 (probe o i m) <-> m < nth i (slots o) 0.
Proof.
  unfold probe. simpl. generalize (slots o) as bs. intros bs. revert bs.
  induction i as [|i IH]; intros bs; simpl.
  - destruct bs; simpl; split; intros H; try tauto; lia.
  - rewrite IH. destruct bs; simpl; [destruct i |]; tauto.
Qed.

Lemma rename_probe o1 o2 i m : rename (swap o1 o2) (probe o1 i m) = probe o2 i m.
Proof.
  unfold probe. simpl. unfold swap. destruct (outline_eq o1 o1); [| congruence]. f_equal.
  rewrite map_app. simpl. f_equal. induction i; simpl; f_equal; auto.
Qed.

(* Two kinds whose part `i` stands under different numbers of variables:
   one term of each, the same but for the kind, of which one is closed
   and the other is not. *)
Theorem slots_are_forced slots o1 o2 i : nth i (slots o1) 0 <> nth i (slots o2) 0 ->
  exists t, ~ (scoped slots 0 t <-> scoped slots 0 (rename (swap o1 o2) t)).
Proof.
  intros D. destruct (Nat.lt_ge_cases (nth i (slots o1) 0) (nth i (slots o2) 0)) as [L | L].
  - exists (probe o1 i (nth i (slots o1) 0)). rewrite rename_probe, !scoped_probe. lia.
  - exists (probe o1 i (nth i (slots o2) 0)). rewrite rename_probe, !scoped_probe. lia.
Qed.

(* So an operation that cannot tell those two kinds apart cannot compute
   the scope. *)
Corollary scope_needs_slots slots o1 o2 i (R : term outline -> Prop) :
  nth i (slots o1) 0 <> nth i (slots o2) 0 ->
  (forall t, R (rename (swap o1 o2) t) <-> R t) -> ~ (forall t, R t <-> scoped slots 0 t).
Proof.
  intros D Inv All. destruct (slots_are_forced slots o1 o2 i D) as [t N]. apply N.
  rewrite <- !All. rewrite Inv. tauto.
Qed.

(* ------------------------------------------------------------ the part a use computes on *)

(* What comparing two values that are not alike comes to: they wait for
   a cell, or they are refused. *)
Inductive outcome := Waits (c : nat) | Refused.

Section Used.
Variable used : outline -> option nat.

(* The cell a value waits for: an empty cell, or what the part its kind
   uses waits for. *)
Fixpoint blocker (v : value outline) : option nat :=
  match v with
  | Empty c _ => Some c
  | VNode o ps =>
      match used o with
      | Some i => (fix at_ (ps : list (value outline)) (i : nat) : option nat :=
                     match ps, i with
                     | [], _ => None
                     | p :: _, 0 => blocker p
                     | _ :: rest, S i => at_ rest i
                     end) ps i
      | None => None
      end
  | _ => None
  end.

(* The engine's outcome for two values that are not alike. *)
Definition verdict (v w : value outline) : outcome :=
  match blocker v with
  | Some c => Waits c
  | None => match blocker w with Some c => Waits c | None => Refused end
  end.
End Used.

(* A use whose part 0 is an empty cell, against a value of a third kind. *)
Definition blocked (o : outline) (c : nat) : value outline := VNode o [Empty c []].

(* Two kinds `o1`, `o2` with one part, the same but that a step of `o1`
   reads the head of that part and `o2` takes no step. Compared with a
   value `w` of a third kind, `blocked o1 c` must wait for `c` (filling
   it may let the use step to `w`) and `blocked o2 c` must be refused (no
   fill makes it `w`). An outcome that sees kinds without `used` gives
   them one outcome; the outcome derived from `used` gives each its own. *)
Theorem used_is_forced o1 o2 (w : value outline) c (V : value outline -> value outline -> outcome) :
  o1 <> o2 -> vrename (swap o1 o2) w = w ->
  (forall v w, V (vrename (swap o1 o2) v) (vrename (swap o1 o2) w) = V v w) ->
  ~ (V (blocked o1 c) w = Waits c /\ V (blocked o2 c) w = Refused).
Proof.
  intros D W Inv [A B]. assert (E : vrename (swap o1 o2) (blocked o1 c) = blocked o2 c).
  { unfold blocked. simpl. unfold swap. destruct (outline_eq o1 o1); [auto | congruence]. }
  rewrite <- Inv, E, W in A. congruence.
Qed.

Theorem verdict_is_right used o1 o2 z c :
  used o1 = Some 0 -> used o2 = None ->
  verdict used (blocked o1 c) (VNode z []) = Waits c /\ verdict used (blocked o2 c) (VNode z []) = Refused.
Proof.
  intros U1 U2. unfold verdict, blocked. simpl. rewrite U1, U2. destruct (used z); auto.
Qed.

(* And `used` must name the part the step reads: a mark on no part
   refuses what a fill would make alike, a mark on a part of a kind that
   takes no step waits where nothing can come. *)
Theorem used_must_be_exact used o c z :
  (used o = None -> verdict used (blocked o c) (VNode z []) = Refused) /\
  (used o = Some 0 -> verdict used (blocked o c) (VNode z []) = Waits c).
Proof.
  unfold verdict, blocked. simpl. split; intros U; rewrite U; auto.
  destruct (used z) as [[|i]|]; auto.
Qed.

(* ------------------------------------------------------------ patterns of depth one *)

Inductive pattern := Any | Kind (o : outline) (parts : list pattern).

Fixpoint matches (p : pattern) (v : value outline) : Prop :=
  match p, v with
  | Any, _ => True
  | Kind o qs, VNode o' ps =>
      o = o' /\ length qs = length ps /\
      (fix each (qs : list pattern) (ps : list (value outline)) : Prop :=
         match qs, ps with
         | q :: qs', p :: ps' => matches q p /\ each qs' ps'
         | _, _ => True
         end) qs ps
  | Kind _ _, _ => False
  end.

(* A test of depth one: the kind of the head, and how many parts. *)
Definition head_is (o : outline) (n : nat) (v : value outline) : Prop :=
  match v with VNode o' ps => o = o' /\ n = length ps | _ => False end.

Definition parts_of (v : value outline) : list (value outline) :=
  match v with VNode _ ps => ps | _ => [] end.

(* A pattern of any depth is a test of depth one on the head, then, for
   each part, a question about that part: whether it matches the pattern
   below. So a rule needs to name no position deeper than the head and its
   parts, where it may ask a question about a part. *)
Theorem deep_is_shallow o qs v :
  matches (Kind o qs) v <->
  head_is o (length qs) v /\ Forall2 (fun q p => matches q p) qs (parts_of v).
Proof.
  destruct v as [l|c|o' ps|k env t]; simpl; try tauto.
  split.
  - intros [E [L M]]. split; [auto |]. clear E. revert ps L M.
    induction qs as [|q qs IH]; intros [|p ps] L M; simpl in *; try discriminate.
    + constructor.
    + destruct M as [M1 M2]. constructor; auto.
  - intros [[E L] F]. split; [auto | split; [auto |]]. clear E L.
    induction F; simpl; tauto.
Qed.

End Least.
