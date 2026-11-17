(* The engine's state and its verbs, as data and a big-step semantics.

   The state has five parts (the table in README.md says who writes and
   who reads each):
   - facts: what was told, a log whose latest entry of a fact holds;
   - cells: how many cells were made, so the next one is new;
   - scope: the open variables, the outermost first, each with its type,
     the value a definition gives it and what a branch knows of it;
   - forces: the context in force of each slot, the latest first;
   - open: the questions being answered.
   Memory (the answers kept with their records) is not a part of the
   state here: Reuse.v proves that an answer kept is what running its rule
   again gives, so memory changes no answer and is left out of what a
   rule can see.

   A rule is a tree of interactions (`prog`): the engine does not look
   inside it, so "for every rule" is a quantifier over these trees. The
   verbs are `Ask` (of a fact, of a question a rule answers, or of a
   reading the engine answers itself), `Tell` (a fact), `Put` (something
   in force for the extent of a body) and `Attempt`. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.

(* ------------------------------------------------------------ the data *)

Fixpoint find {A} (l : list (nat * A)) (k : nat) : option A :=
  match l with
  | [] => None
  | (k', v) :: rest => if Nat.eqb k k' then Some v else find rest k
  end.

Record binding := Binding { type_ : nat; value : option nat; known : option nat }.

Record state := State {
  facts : list (nat * nat);
  cells : nat;
  scope : list binding;
  forces : list (nat * option nat);
  open : list nat;
}.

Inductive result := Ok (v : nat) | Wrong | Waits (f : nat).

Definition ok (r : result) : bool := match r with Ok _ => true | _ => false end.

(* What can be asked: a fact, a question a rule answers, or one of the
   engine's readings of the run. *)
Inductive question :=
  | Fact (f : nat)
  | Ruled (q : nat)
  | Depth
  | TypeAt (level : nat)
  | ValueAt (level : nat)
  | KnownAt (level : nat)
  | InForce (slot : nat)
  | NewCell.

(* What can be put in force for an extent. *)
Inductive put :=
  | Bind (type_ : nat)
  | Define (type_ value : nat)
  | Refine (level value : nat)
  | Context (slot : nat) (value : option nat).

Inductive prog :=
  | Ret (r : result)
  | Ask (q : question) (k : result -> prog)
  | Tell (f v : nat) (k : result -> prog)
  | Put (p : put) (body : prog) (k : result -> prog)
  | Attempt (body : prog) (k : result -> prog).

(* ------------------------------------------------------ the operations *)

Definition code (o : option nat) : nat := match o with None => 0 | Some v => S v end.

Definition with_facts s l := State l (cells s) (scope s) (forces s) (open s).
Definition with_cells s n := State (facts s) n (scope s) (forces s) (open s).
Definition with_scope s c := State (facts s) (cells s) c (forces s) (open s).
Definition with_forces s x := State (facts s) (cells s) (scope s) x (open s).
Definition with_open s o := State (facts s) (cells s) (scope s) (forces s) o.

Definition entry_reading (s : state) (level : nat) (see : binding -> nat) :=
  match nth_error (scope s) level with Some b => Ok (see b) | None => Wrong end.

(* The engine's own answers: none of them runs a rule. *)
Definition reading (s : state) (q : question) : option (result * state) :=
  match q with
  | Fact f => Some (match find (facts s) f with Some v => Ok v | None => Waits f end, s)
  | Ruled _ => None
  | Depth => Some (Ok (length (scope s)), s)
  | TypeAt l => Some (entry_reading s l type_, s)
  | ValueAt l => Some (entry_reading s l (fun b => code (value b)), s)
  | KnownAt l => Some (entry_reading s l (fun b => code (known b)), s)
  | InForce c => Some (Ok (match find (forces s) c with Some o => code o | None => 0 end), s)
  | NewCell => Some (Ok (cells s), with_cells s (S (cells s)))
  end.

Fixpoint set_nth {A} (l : list A) (n : nat) (a : A) : list A :=
  match l, n with
  | [], _ => []
  | _ :: rest, 0 => a :: rest
  | x :: rest, S n => x :: set_nth rest n a
  end.

Lemma length_set_nth {A} (l : list A) i a : length (set_nth l i a) = length l.
Proof. revert i. induction l; intros [|i]; simpl; auto. Qed.

(* Putting something in force. A branch refines a variable nothing is
   known of yet: what is known only grows. *)
Definition enter (p : put) (s : state) : option state :=
  match p with
  | Bind t => Some (with_scope s (scope s ++ [Binding t None None]))
  | Define t v => Some (with_scope s (scope s ++ [Binding t (Some v) None]))
  | Refine l v =>
      match nth_error (scope s) l with
      | Some (Binding t d None) => Some (with_scope s (set_nth (scope s) l (Binding t d (Some v))))
      | _ => None
      end
  | Context c v => Some (with_forces s ((c, v) :: forces s))
  end.

(* At the end of an extent what was in force around comes back. *)
Definition restore (s s1 : state) := State (facts s1) (cells s1) (scope s) (forces s) (open s1).

Definition opened (q : nat) (s : state) := with_open s (q :: open s).
Definition closed (s s1 : state) := with_open s1 (open s).

(* Taking back what a failed body did: the log is cut to where it was, as
   the engine pops its entries to a mark. The count of cells is not taken
   back, as in the engine: a failure may name a cell it made (it waits for
   it), so a name is never given to a second cell. *)
Definition undo (s s1 : state) :=
  State (skipn (length (facts s1) - length (facts s)) (facts s1)) (cells s1) (scope s1) (forces s1) (open s1).

Definition settle (s s1 : state) (r : result) := if ok r then s1 else undo s s1.

Lemma skip_front {A} (l m : list A) : skipn (length l) (l ++ m) = m.
Proof. induction l; simpl; auto. Qed.

Section Engine.

(* How two answers told of one fact join; None refuses. *)
Variable join : nat -> nat -> option nat.
(* The rule of each question a rule answers. *)
Variable rule : nat -> prog.

Definition tell_fact (s : state) (f v : nat) : option state :=
  match find (facts s) f with
  | None => Some (with_facts s ((f, v) :: facts s))
  | Some w =>
      match join w v with
      | None => None
      | Some u => if Nat.eqb u w then Some s else Some (with_facts s ((f, u) :: facts s))
      end
  end.

Lemma tell_frame s f v s1 :
  tell_fact s f v = Some s1 ->
  cells s1 = cells s /\ scope s1 = scope s /\ forces s1 = forces s /\ open s1 = open s.
Proof.
  unfold tell_fact. destruct (find (facts s) f) as [w|]; [destruct (join w v) as [u|]; [destruct (Nat.eqb u w)|]|];
    intros e; inversion e; subst; auto.
Qed.

Inductive run : state -> prog -> result -> state -> Prop :=
  | run_ret s r : run s (Ret r) r s
  | run_ask s q k r s1 r2 s2 :
      asked s q r s1 -> run s1 (k r) r2 s2 -> run s (Ask q k) r2 s2
  | run_tell s f v k s1 r2 s2 :
      tell_fact s f v = Some s1 -> run s1 (k (Ok 0)) r2 s2 -> run s (Tell f v k) r2 s2
  | run_tell_refused s f v k r2 s2 :
      tell_fact s f v = None -> run s (k Wrong) r2 s2 -> run s (Tell f v k) r2 s2
  | run_put s p body k s0 r s1 r2 s2 :
      enter p s = Some s0 -> run s0 body r s1 -> run (restore s s1) (k r) r2 s2 ->
      run s (Put p body k) r2 s2
  | run_put_refused s p body k r2 s2 :
      enter p s = None -> run s (k Wrong) r2 s2 -> run s (Put p body k) r2 s2
  | run_attempt s body k r s1 r2 s2 :
      run s body r s1 -> run (settle s s1 r) (k r) r2 s2 -> run s (Attempt body k) r2 s2
with asked : state -> question -> result -> state -> Prop :=
  | asked_here s q r s1 : reading s q = Some (r, s1) -> asked s q r s1
  | asked_ruled s q r s1 :
      ~ In q (open s) -> run (opened q s) (rule q) r s1 ->
      asked s (Ruled q) r (settle s (closed s s1) r)
  | asked_cycle s q : In q (open s) -> asked s (Ruled q) Wrong s.

Scheme run_mut := Induction for run Sort Prop
  with asked_mut := Induction for asked Sort Prop.

(* ---------------------------------------------------------- determinism *)

Theorem deterministic :
  forall s p r1 s1, run s p r1 s1 -> forall r2 s2, run s p r2 s2 -> r1 = r2 /\ s1 = s2.
Proof.
  apply (run_mut
    (fun s p r1 s1 _ => forall r2 s2, run s p r2 s2 -> r1 = r2 /\ s1 = s2)
    (fun s q r1 s1 _ => forall r2 s2, asked s q r2 s2 -> r1 = r2 /\ s1 = s2)).
  - intros s r r2 s2 H. inversion H; subst; auto.
  - intros s q k r s1 r2 s2 _ IH1 _ IH2 r3 s3 H. inversion H; subst.
    match goal with Ha : asked _ _ _ _ |- _ => destruct (IH1 _ _ Ha); subst end. eauto.
  - intros s f v k s1 r2 s2 e _ IH r3 s3 H. inversion H; subst; [|congruence].
    match goal with Ht : tell_fact _ _ _ = Some _ |- _ => rewrite e in Ht; inversion Ht; subst end. eauto.
  - intros s f v k r2 s2 e _ IH r3 s3 H. inversion H; subst; [congruence|]. eauto.
  - intros s p body k s0 r s1 r2 s2 e _ IH1 _ IH2 r3 s3 H. inversion H; subst; [|congruence].
    match goal with He : enter _ _ = Some _ |- _ => rewrite e in He; inversion He; subst end.
    match goal with Hb : run _ body _ _ |- _ => destruct (IH1 _ _ Hb); subst end. eauto.
  - intros s p body k r2 s2 e _ IH r3 s3 H. inversion H; subst; [congruence|]. eauto.
  - intros s body k r s1 r2 s2 _ IH1 _ IH2 r3 s3 H. inversion H; subst.
    match goal with Hb : run _ body _ _ |- _ => destruct (IH1 _ _ Hb); subst end. eauto.
  - intros s q r s1 e r2 s2 H. inversion H; subst; simpl in e; try discriminate.
    match goal with Hr : reading _ _ = Some _ |- _ => rewrite e in Hr; inversion Hr; auto end.
  - intros s q r s1 n _ IH r2 s2 H. inversion H; subst.
    + discriminate.
    + match goal with Hb : run _ (rule q) _ _ |- _ => destruct (IH _ _ Hb); subst; auto end.
    + contradiction.
  - intros s q i r2 s2 H. inversion H; subst; [discriminate | contradiction | auto].
Qed.

(* ------------------------------------------------- what a run keeps whole *)

(* What is put ends with its extent, and the questions open after a run
   are those open before it. *)
Theorem extent :
  forall s p r s1, run s p r s1 ->
  scope s1 = scope s /\ forces s1 = forces s /\ open s1 = open s.
Proof.
  apply (run_mut
    (fun s p r s1 _ => scope s1 = scope s /\ forces s1 = forces s /\ open s1 = open s)
    (fun s q r s1 _ => scope s1 = scope s /\ forces s1 = forces s /\ open s1 = open s));
    simpl; intros.
  - auto.
  - destruct H as [? [? ?]], H0 as [? [? ?]]. repeat split; congruence.
  - destruct H as [? [? ?]]. unfold tell_fact in e.
    destruct (find (facts s) f) as [w|]; [destruct (join w v) as [u|]; [destruct (Nat.eqb u w)|]|];
      inversion e; subst; simpl in *; repeat split; congruence.
  - auto.
  - destruct H0 as [? [? ?]]. destruct H as [_ [_ ?]]. simpl in *.
    destruct p; simpl in e; [| | destruct (nth_error (scope s) level) as [[? ? []]|] |];
      inversion e; subst; simpl in *; repeat split; congruence.
  - auto.
  - destruct H as [? [? ?]], H0 as [? [? ?]].
    unfold settle in *; destruct (ok r); unfold undo in *; simpl in *; repeat split; congruence.
  - destruct q; simpl in e; inversion e; subst; auto.
  - destruct H as [? [? ?]]. simpl in *.
    unfold settle in *; destruct (ok r); unfold undo, closed in *; simpl in *; repeat split; congruence.
  - auto.
Qed.

(* A run only adds to the log of facts and to the count of cells. *)
Theorem grows :
  forall s p r s1, run s p r s1 ->
  (exists l, facts s1 = l ++ facts s) /\ cells s <= cells s1.
Proof.
  apply (run_mut
    (fun s p r s1 _ => (exists l, facts s1 = l ++ facts s) /\ cells s <= cells s1)
    (fun s q r s1 _ => (exists l, facts s1 = l ++ facts s) /\ cells s <= cells s1));
    simpl; intros.
  - split; [exists []; auto | lia].
  - destruct H as [[l1 e1] c1], H0 as [[l2 e2] c2].
    split; [exists (l2 ++ l1); rewrite e2, e1, app_assoc; auto | lia].
  - destruct H as [[l e1] c1]. unfold tell_fact in e.
    destruct (find (facts s) f) as [w|]; [destruct (join w v) as [u|]; [destruct (Nat.eqb u w)|]|];
      inversion e; subst; simpl in *.
    + split; [exists l; auto | lia].
    + split; [exists (l ++ [(f, u)]); rewrite e1, <- app_assoc; auto | lia].
    + split; [exists (l ++ [(f, v)]); rewrite e1, <- app_assoc; auto | lia].
  - auto.
  - destruct H as [[l1 e1] c1], H0 as [[l2 e2] c2]. simpl in *.
    destruct p; simpl in e; [| | destruct (nth_error (scope s) level) as [[? ? []]|] |];
      inversion e; subst; simpl in *;
      (split; [exists (l2 ++ l1); rewrite e2, e1, app_assoc; auto | lia]).
  - auto.
  - destruct H as [[l1 e1] c1], H0 as [[l2 e2] c2]. unfold settle in *.
    destruct (ok r) eqn:o; simpl in *.
    + split; [exists (l2 ++ l1); rewrite e2, e1, app_assoc; auto | lia].
    + unfold undo in *; simpl in *.
      rewrite e1, length_app, Nat.add_sub, skip_front in e2. (* the log is cut back *)
      split; [exists l2; auto | lia].
  - destruct q; simpl in e; inversion e; subst; simpl; (split; [exists []; auto | lia]).
  - destruct H as [[l e1] c1]. unfold settle, closed, undo; simpl in *.
    destruct (ok r); simpl.
    + split; [exists l; auto | lia].
    + rewrite e1, length_app, Nat.add_sub, skip_front. split; [exists []; auto | lia].
  - split; [exists []; auto | lia].
Qed.

(* A failed attempt gives back exactly the state before it, but for the
   cells it made, which stay made and empty: taking back by cutting the
   log to a mark is the same as never having run. *)
Theorem undo_restores : forall s p r s1, run s p r s1 -> undo s s1 = with_cells s (cells s1).
Proof.
  intros s p r s1 H. destruct (grows _ _ _ _ H) as [[l e] _].
  destruct (extent _ _ _ _ H) as [e1 [e2 e3]].
  destruct s as [F C S X O], s1 as [F1 C1 S1 X1 O1]; unfold undo; simpl in *; subst.
  rewrite length_app, Nat.add_sub, skip_front. reflexivity.
Qed.

Corollary attempt_failed_restores :
  forall s body r s1, run s body r s1 -> ok r = false -> settle s s1 r = with_cells s (cells s1).
Proof. intros. unfold settle. rewrite H0. eapply undo_restores; eauto. Qed.

Lemma undo_closed s q b r s1 :
  run (opened q s) b r s1 -> undo s (closed s s1) = with_cells s (cells s1).
Proof.
  intros Hb. destruct (grows _ _ _ _ Hb) as [[l e] _]. destruct (extent _ _ _ _ Hb) as [e1 [e2 e3]].
  destruct s as [F C S X O], s1 as [F1 C1 S1 X1 O1]; unfold undo, closed, opened, with_open in *; simpl in *; subst.
  rewrite length_app, Nat.add_sub, skip_front. reflexivity.
Qed.

(* A question whose rule has no answer leaves nothing either. *)
Corollary refused_leaves_nothing :
  forall s q r s1, asked s (Ruled q) r s1 -> ok r = false -> s1 = with_cells s (cells s1).
Proof.
  intros s q r s1 H o.
  inversion H as [? ? ? ? Hr | | ]; subst; [simpl in Hr; discriminate | | match goal with |- ?x = _ => destruct x; reflexivity end].
  unfold settle. rewrite o.
  match goal with Hb : run _ (rule q) _ _ |- _ =>
    destruct (grows _ _ _ _ Hb) as [[l e] _]; destruct (extent _ _ _ _ Hb) as [e1 [e2 e3]] end.
  destruct s as [F C S X O], s2 as [F1 C1 S1 X1 O1]; unfold undo, closed, opened, with_open in *; simpl in *; subst.
  rewrite length_app, Nat.add_sub, skip_front. reflexivity.
Qed.

End Engine.
