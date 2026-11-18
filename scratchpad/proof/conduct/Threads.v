(* Several threads over a finished store, joined after.

   Each thread runs some blocks in a store of its own laid over a common
   frozen store; afterwards the stores are joined, and waking goes on
   from the join. The model is `Wakes.v`'s: a store that joins, checks
   that are monotone.

   - `sound_stores_end_alike`: call a store sound for a frozen store f
     where it is above f and below every store above f that no check
     changes. Every store a thread reaches from f is sound
     (`reached_is_sound`), the join of two sound stores is sound
     (`join_is_sound`), and a run from a sound store reaches only sound
     stores (`runs_stay_sound`). From any sound store, running to the end
     ends where one thread running every block in any order ends. So any
     number of threads, any division of the blocks among them, any number
     of rounds of running apart and joining: one result.
   - `conflict_in_every_order`: where the join of two threads' stores is
     the refusal (the top), every order ends refused.

   What it rests on: each thread's store only grows from the frozen one
   by what its checks tell (no thread takes back what another may have
   read), and the join of two stores is the join of the facts they hold.
   The second fails where two threads name two different things by one
   name: the design numbers the cells a run makes, and two threads over
   one frozen store each make "the next" cell (`Cells.v`).

   The least identity of a cell:
   - `identity_is_what_made_it`: a naming of cells under which the cells
     of every schedule get distinct names, and a cell gets the same name
     in every schedule it is made in, names each cell by a function of
     what made it alone. A schedule is any order in which the cells of a
     run are made, on any threads.
   - `counting_is_not_schedule_free`: numbering cells in the order made
     gives one cell two names in two schedules.
   - `shape_is_not_enough`: naming a cell by something two of its makers
     share (the shape of the question, which the key keeps) gives two
     cells of one schedule one name.
   What made a cell is its occurrence: the block it was made for, the
   questions asked down to the rule that made it, and its place among the
   cells that rule made itself. Each is the same in every schedule,
   because a rule is a deterministic function of what it read and what it
   reads is final. *)
From Stdlib Require Import List Arith Relations.
From Proof Require Import Wakes.
Import ListNotations.

Section Threads.
Variable store : Type.
Variable join : store -> store -> store.
Hypothesis join_comm : forall a b, join a b = join b a.
Hypothesis join_assoc : forall a b c, join (join a b) c = join a (join b c).
Hypothesis join_idem : forall a, join a a = a.
Variable blocks : list (store -> store).
Hypothesis monotone : forall c a b, In c blocks -> below store join a b -> below store join (c a) (c b).

Local Abbreviation below := (Wakes.below store join).
Local Abbreviation runs := (Wakes.runs store join blocks).
Local Abbreviation quiescent := (Wakes.quiescent store join blocks).
Local Abbreviation rise := (runs_rise store join join_assoc join_idem blocks).
Local Abbreviation reached := (reached_below store join join_assoc blocks monotone).
Local Abbreviation trans := (below_trans store join join_assoc).

(* A thread runs some of the blocks: its runs are runs of the program. *)
Lemma thread_runs (mine : list (store -> store)) a b :
  incl mine blocks -> Wakes.runs store join mine a b -> runs a b.
Proof.
  intros I R. induction R as [x y S | x | x y z R1 IH1 R2 IH2].
  - apply rt_step. inversion S as [c x' H N]; subst. constructor; auto.
  - apply rt_refl.
  - eapply rt_trans; eauto.
Qed.

Definition sound (f s : store) := below f s /\ forall q, below f q -> quiescent q -> below s q.

Theorem reached_is_sound f s : runs f s -> sound f s.
Proof.
  intros R. split.
  - apply rise; auto.
  - intros q B Q. apply (reached f); auto.
Qed.

Theorem join_is_sound f s1 s2 : sound f s1 -> sound f s2 -> sound f (join s1 s2).
Proof.
  intros [B1 Q1] [B2 Q2]. split.
  - apply (trans _ s1); [exact B1 | apply (join_above store join join_assoc join_idem)].
  - intros q B Q. apply (below_join store join join_assoc); auto.
Qed.

Theorem runs_stay_sound f s s1 : sound f s -> runs s s1 -> sound f s1.
Proof.
  intros [B Q] R. split.
  - apply (trans _ s); [exact B | apply rise; auto].
  - intros q Bq Qq. apply (reached s); auto.
Qed.

(* From any sound store, the end is the end one thread reaches. *)
Theorem sound_stores_end_alike f s e e' :
  sound f s -> runs s e -> quiescent e -> runs f e' -> quiescent e' -> e = e'.
Proof.
  intros S R Q R' Q'. destruct (runs_stay_sound f s e S R) as [Be Qe].
  apply (below_antisym store join join_comm).
  - apply Qe; auto. apply rise; auto.
  - apply (reached f); auto.
Qed.

(* Two threads from the frozen store, joined, then woken to the end. *)
Corollary two_threads_end_alike f mine theirs s1 s2 e e' :
  incl mine blocks -> incl theirs blocks ->
  Wakes.runs store join mine f s1 -> Wakes.runs store join theirs f s2 ->
  runs (join s1 s2) e -> quiescent e -> runs f e' -> quiescent e' -> e = e'.
Proof.
  intros I1 I2 R1 R2 R Q R' Q'. apply (sound_stores_end_alike f (join s1 s2)); auto.
  apply join_is_sound; apply reached_is_sound; [apply (thread_runs mine) | apply (thread_runs theirs)]; auto.
Qed.

(* A refusal is the top of the store. *)
Variable top : store.
Hypothesis top_absorbs : forall a, join top a = top.

Theorem conflict_in_every_order f s1 s2 e :
  sound f s1 -> sound f s2 -> join s1 s2 = top -> runs f e -> quiescent e -> e = top.
Proof.
  intros S1 S2 J R Q. destruct (join_is_sound f s1 s2 S1 S2) as [_ Below].
  rewrite J in Below. specialize (Below e). unfold Wakes.below in Below.
  rewrite top_absorbs in Below. symmetry. apply Below; auto. apply rise; auto.
Qed.

End Threads.

(* ------------------------------------------- the identity of a cell *)

Section Names.
(* What made a cell, and the names a run may give. A schedule lists the
   cells of a run in the order they are made; a naming gives the cell at
   each place of a schedule a name. *)
Variable event name : Type.
Variable naming : list event -> nat -> name.

Definition distinct := forall s i j e e',
  NoDup s -> nth_error s i = Some e -> nth_error s j = Some e' -> i <> j -> naming s i <> naming s j.

Definition schedule_free := forall s t i j e,
  NoDup s -> NoDup t -> nth_error s i = Some e -> nth_error t j = Some e -> naming s i = naming t j.

Lemma nth_in_nodup {A} (s : list A) i e e' j :
  NoDup s -> nth_error s i = Some e -> nth_error s j = Some e' -> e <> e' -> i <> j.
Proof. intros _ H1 H2 N E. subst. rewrite H1 in H2. inversion H2. auto. Qed.

Theorem identity_is_what_made_it :
  schedule_free -> distinct ->
  exists n : event -> name,
    (forall s i e, NoDup s -> nth_error s i = Some e -> naming s i = n e) /\
    (forall s e e', NoDup s -> In e s -> In e' s -> e <> e' -> n e <> n e').
Proof.
  intros F D. exists (fun e => naming [e] 0). split.
  - intros s i e N H. apply (F s [e] i 0 e); auto. constructor; [intros [] | constructor].
  - intros s e e' N I I' X.
    destruct (In_nth_error s e I) as [i Hi]. destruct (In_nth_error s e' I') as [j Hj].
    rewrite <- (F s [e] i 0 e N), <- (F s [e'] j 0 e' N); auto;
      try (constructor; [intros [] | constructor]).
    apply (D s i j e e'); auto. eapply nth_in_nodup; eauto.
Qed.

(* A naming through something two makers share is not distinct. *)
Theorem shape_is_not_enough {K} (shape : event -> K) (by_shape : K -> nat -> name) s i j e e' :
  (forall s i e, nth_error s i = Some e -> naming s i = by_shape (shape e) 0) ->
  NoDup s -> nth_error s i = Some e -> nth_error s j = Some e' -> e <> e' -> shape e = shape e' ->
  ~ distinct.
Proof.
  intros By N Hi Hj X E D. apply (D s i j e e' N Hi Hj); [eapply nth_in_nodup; eauto |].
  rewrite (By s i e Hi), (By s j e' Hj), E. auto.
Qed.

End Names.

(* Numbering cells in the order made: two cells made in two orders. *)
Theorem counting_is_not_schedule_free : ~ schedule_free nat nat (fun _ i => i).
Proof.
  intros F. assert (N : NoDup [0; 1]) by (repeat constructor; simpl; intuition discriminate).
  assert (M : NoDup [1; 0]) by (repeat constructor; simpl; intuition discriminate).
  specialize (F [0; 1] [1; 0] 0 1 0 N M eq_refl eq_refl). discriminate.
Qed.
