(** A fair run that never ends, where a turn that waits may take any rank.

    The rule here: a turn either makes its measure go down, or waits and may
    then give the next turn any measure. A program it accepts:

    ```
    f = function (n: Natural) {
        x = make_signal(level);              // the thread owes x
        spawn(function () { set_signal(x) }, given = [x]);
        budget = n;
        loop wait_then_recurse (signals [x]) {
            observe x unset => { mutable budget = budget + 1; wait_then_recurse() }
            x set, budget == 0 => { wait_then_recurse.break() }
            x set, budget > 0 => { f(budget - 1); mutable budget = budget - 1; wait_then_recurse() }
        }
    };
    ```

    The ranks of the run are the measures of that program: [(n, 1, _)] for
    [f(n)] and [(budget, 0, _)] for a turn of the loop, in lexicographic
    order, with a last place for the steps inside a frame. Every call goes
    down. Only the two turns that wait go up, from [(k, 0, _)] to
    [(k + 1, 0, _)] and [(k + 2, 0, _)], above the ceiling [(k, 1, _)] of the
    loop. [termination.v] refuses exactly that.

    Round [k] of the run takes eight steps, from [f(k)] to [f(k + 1)]:

    1. [f(k)] makes the signal [k];
    2. spawns thread [k + 1], giving it the signal;
    3. enters the loop, which names the signal;
    4. and 5. waits on it twice, while it is unset;
    6. thread [k + 1] sets it;
    7. and ends;
    8. the turn of the loop calls [f(k + 1)].

    The first thread steps in every round, and every other thread ends in
    its round, so the run is fair. No turn waits on a set signal. *)

From stdpp Require Import base list decidable sets.
From luminus.waits Require Import system.
From stdpp Require Import options.

Definition rank : Type := nat * nat * nat.

Definition rank_lt (a b : rank) : Prop :=
  a.1.1 < b.1.1 ∨ (a.1.1 = b.1.1 ∧ (a.1.2 < b.1.2 ∨ (a.1.2 = b.1.2 ∧ a.2 < b.2))).

Lemma rank_lt_wf : well_founded rank_lt.
Proof.
  intros [[a b] c]. revert b c. induction a as [a IHa] using lt_wf_ind.
  intros b. induction b as [b IHb] using lt_wf_ind.
  intros c. induction c as [c IHc] using lt_wf_ind.
  constructor. intros [[a' b'] c'] Hlt. unfold rank_lt in Hlt. simpl in Hlt.
  destruct Hlt as [Ha|[-> [Hb|[-> Hc]]]]; [by apply IHa|by apply IHb|by apply IHc].
Qed.

Lemma rank_lt_trans a b d : rank_lt a b → rank_lt b d → rank_lt a d.
Proof. unfold rank_lt. lia. Qed.

Section run.
  Notation frame := (frame (Rank := rank)).
  Notation thread := (thread (Rank := rank)).
  Notation config := (config (Level := nat) (Rank := rank)).
  (** A turn that waits may take any rank. *)
  Notation step := (step lt rank_lt (λ _ _, True)).

  Definition ceiling0 : rank := (1, 0, 0).

  (** The ids of the ancestors of [f(k)], nearest first. *)
  Fixpoint ancestors_of_f (k : nat) : list nat :=
    match k with
    | 0 => []
    | S k => 5 * k + 4 :: 5 * k + 3 :: 5 * k + 2 :: 5 * k :: ancestors_of_f k
    end.

  (** The frames of round [k]: [f(k)], the root of the thread it spawns, and
      the three turns of its loop. *)
  Definition frame_f (k : nat) (r : rank) : frame := Frame (5 * k) (ancestors_of_f k) (3 * k) r.
  Definition frame_child (k : nat) (r : rank) : frame :=
    Frame (5 * k + 1) (5 * k :: ancestors_of_f k) (3 * k + 1) r.
  Definition frame_loop (k : nat) (r : rank) : frame :=
    Frame (5 * k + 2) (5 * k :: ancestors_of_f k) (3 * k + 2) r.
  Definition frame_turn2 (k : nat) (r : rank) : frame :=
    Frame (5 * k + 3) (5 * k + 2 :: 5 * k :: ancestors_of_f k) (3 * k + 2) r.
  Definition frame_turn3 (k : nat) (r : rank) : frame :=
    Frame (5 * k + 4) (5 * k + 3 :: 5 * k + 2 :: 5 * k :: ancestors_of_f k) (3 * k + 2) r.

  (** What stays below [f(k)] on the stack of the first thread. *)
  Fixpoint below_f (k : nat) : list frame :=
    match k with
    | 0 => []
    | S k =>
        frame_turn3 k (k + 2, 0, 8) :: frame_turn2 k (k + 1, 0, 8) :: frame_loop k (k, 0, 8)
          :: frame_f k (k, 1, 1) :: below_f k
    end.

  Fixpoint set_before (k : nat) : list nat :=
    match k with 0 => [] | S k => k :: set_before k end.

  Fixpoint activations_before (k : nat) : list (activation (Rank := rank)) :=
    match k with
    | 0 => [Activation [] ceiling0]
    | S k => activations_before k ++
        [Activation [] (k, 1, 3); Activation [k] (k, 1, 2); Activation [] (k + 2, 0, 9)]
    end.

  Lemma length_activations_before k : length (activations_before k) = 3 * k + 1.
  Proof. induction k as [|k IH]; simpl; [done|]. rewrite length_app, IH. simpl. lia. Qed.

  Definition ended : thread := Thread [] [].

  Definition first (stack : list frame) (owed : list nat) : thread := Thread stack owed.

  (** The configuration after [i] steps of round [k]. *)
  Definition at_step (k i : nat) : config :=
    let levels := replicate k 0 ++ [0] in
    let spawned (child : list frame) (owed : list nat) :=
      replicate k ended ++ [Thread child owed] in
    let activations := activations_before k ++ [Activation [] (k, 1, 3); Activation [k] (k, 1, 2)] in
    let turns := frame_loop k (k, 0, 8) :: frame_f k (k, 1, 1) :: below_f k in
    match i with
    | 0 => Config (first (frame_f k (k, 1, 4) :: below_f k) [] :: replicate k ended)
             (replicate k 0) (set_before k) (activations_before k) (5 * k + 1)
    | 1 => Config (first (frame_f k (k, 1, 3) :: below_f k) [k] :: replicate k ended)
             levels (set_before k) (activations_before k) (5 * k + 1)
    | 2 => Config (first (frame_f k (k, 1, 2) :: below_f k) [] :: spawned [frame_child k (0, 0, 1)] [k])
             levels (set_before k) (activations_before k ++ [Activation [] (k, 1, 3)]) (5 * k + 2)
    | 3 => Config (first (frame_loop k (k, 0, 9) :: frame_f k (k, 1, 1) :: below_f k) []
               :: spawned [frame_child k (0, 0, 1)] [k])
             levels (set_before k) activations (5 * k + 3)
    | 4 => Config (first (frame_turn2 k (k + 1, 0, 9) :: turns) [] :: spawned [frame_child k (0, 0, 1)] [k])
             levels (set_before k) activations (5 * k + 4)
    | 5 => Config (first (frame_turn3 k (k + 2, 0, 9) :: frame_turn2 k (k + 1, 0, 8) :: turns) []
               :: spawned [frame_child k (0, 0, 1)] [k])
             levels (set_before k) activations (5 * k + 5)
    | 6 => Config (first (frame_turn3 k (k + 2, 0, 9) :: frame_turn2 k (k + 1, 0, 8) :: turns) []
               :: spawned [frame_child k (0, 0, 0)] [])
             levels (k :: set_before k) activations (5 * k + 5)
    | _ => Config (first (frame_turn3 k (k + 2, 0, 9) :: frame_turn2 k (k + 1, 0, 8) :: turns) []
               :: spawned [] [])
             levels (k :: set_before k) activations (5 * k + 5)
    end.

  Definition label_at (k i : nat) : nat * kind :=
    match i with
    | 0 => (0, Make)
    | 1 => (0, Spawn)
    | 2 => (0, Call)
    | 3 => (0, Wait k)
    | 4 => (0, Wait k)
    | 5 => (S k, SetSignal k)
    | 6 => (S k, Return)
    | _ => (0, Call)
    end.

  Definition configs (j : nat) : config := at_step (j / 8) (j mod 8).
  Definition labels (j : nat) : nat * kind := label_at (j / 8) (j mod 8).

  Lemma step_eq (c c' c'' : config) t k : step c t k c' → c' = c'' → step c t k c''.
  Proof. by intros ? <-. Qed.

  Lemma lookup_spawned {A} k (e x : A) t :
    (replicate k e ++ [x]) !! t =
      if decide (t < k) then Some e else if decide (t = k) then Some x else None.
  Proof.
    destruct (decide (t < k)).
    - rewrite lookup_app_l by (by rewrite length_replicate). by apply lookup_replicate_2.
    - rewrite lookup_app_r by (rewrite length_replicate; lia). rewrite length_replicate.
      destruct (decide (t = k)) as [->|]; [by rewrite Nat.sub_diag|].
      apply lookup_ge_None_2. simpl. lia.
  Qed.

  Lemma insert_spawned {A} k (e x y : A) :
    <[k := y]> (replicate k e ++ [x]) = replicate k e ++ [y].
  Proof.
    rewrite <-(length_replicate k e) at 1. rewrite <-(Nat.add_0_r (length _)).
    by rewrite insert_app_r.
  Qed.

  Lemma filter_given (k : nat) : filter (λ o, o ∉ [k]) [k] = [].
  Proof. rewrite filter_cons_False by set_solver. done. Qed.

  Lemma filter_set (k : nat) : filter (λ o, o ≠ k) [k] = [].
  Proof. rewrite filter_cons_False; [done|tauto]. Qed.

  Lemma activation_of_loop k (A1 A2 : activation (Rank := rank)) :
    (activations_before k ++ [A1; A2]) !! (3 * k + 2) = Some A2.
  Proof.
    rewrite lookup_app_r by (rewrite length_activations_before; lia).
    rewrite length_activations_before. by replace (3 * k + 2 - (3 * k + 1)) with 1 by lia.
  Qed.

  Ltac rank_lia := unfold rank_lt; simpl; lia.

  (** Two configurations of the run are equal, place by place. *)
  Ltac same_config :=
    unfold taken, replace, child, with_rank, frame_f, frame_child, frame_loop, frame_turn2,
      frame_turn3, first;
    simpl;
    rewrite ?length_app, ?length_activations_before, ?length_replicate, ?filter_given,
      ?filter_set; simpl;
    repeat (first [reflexivity|lia|f_equal]).

  Lemma round_step k i :
    i < 7 → step (at_step k i) (label_at k i).1 (label_at k i).2 (at_step k (S i)).
  Proof.
    intros Hi.
    destruct i as [|[|[|[|[|[|[|i]]]]]]]; [| | | | | | |lia]; simpl.
    - (* Make *)
      eapply step_eq.
      { eapply step_make with (rest := (k, 1, 3)) (l := 0); [reflexivity|rank_lia]. }
      simpl. same_config.
    - (* Spawn *)
      eapply step_eq.
      { eapply step_spawn with (given := [k]) (rest := (k, 1, 2)) (r := (0, 0, 1));
          [reflexivity|set_solver|rank_lia|rank_lia]. }
      simpl. same_config.
    - (* Call *)
      eapply step_eq.
      { eapply step_call with (signals := [k]) (rest := (k, 1, 1)) (r := (k, 0, 9));
          [reflexivity|rank_lia|rank_lia|].
        apply Forall_singleton. simpl. rewrite length_app, length_replicate. simpl. lia. }
      simpl. rewrite <-app_assoc. simpl. same_config.
    - (* Wait *)
      eapply step_eq.
      { eapply step_wait with (s := k) (ceiling := (k, 1, 2)) (rest := (k, 0, 8)) (r := (k + 1, 0, 9));
          [reflexivity| | | |rank_lia|done].
        - unfold ceiling_of. cbn [at_step config_activations frame_activation frame_loop frame_turn2].
          by rewrite activation_of_loop.
        - unfold signals_of. cbn [at_step config_activations frame_activation frame_loop frame_turn2].
          rewrite activation_of_loop. simpl. left.
        - exists 0. split; [cbn [at_step config_levels];
            by rewrite lookup_spawned, decide_False, decide_True by lia|].
          intros o lo Ho. by apply elem_of_nil in Ho. }
      simpl. same_config.
    - (* Wait *)
      eapply step_eq.
      { eapply step_wait with (s := k) (ceiling := (k, 1, 2)) (rest := (k + 1, 0, 8))
          (r := (k + 2, 0, 9)); [reflexivity| | | |rank_lia|done].
        - unfold ceiling_of. cbn [at_step config_activations frame_activation frame_loop frame_turn2].
          by rewrite activation_of_loop.
        - unfold signals_of. cbn [at_step config_activations frame_activation frame_loop frame_turn2].
          rewrite activation_of_loop. simpl. left.
        - exists 0. split; [cbn [at_step config_levels];
            by rewrite lookup_spawned, decide_False, decide_True by lia|].
          intros o lo Ho. by apply elem_of_nil in Ho. }
      simpl. same_config.
    - (* SetSignal, by the spawned thread *)
      eapply step_eq.
      { eapply step_set with (rest := (0, 0, 0)) (f := frame_child k (0, 0, 1)) (fs := [])
          (owed := [k]); [|left|rank_lia].
        simpl. rewrite lookup_spawned, decide_False, decide_True by lia. reflexivity. }
      simpl. rewrite insert_spawned. same_config.
    - (* Return, by the spawned thread *)
      eapply step_eq.
      { eapply step_return with (f := frame_child k (0, 0, 0)) (fs := []) (owed := []); [|done].
        simpl. rewrite lookup_spawned, decide_False, decide_True by lia. reflexivity. }
      unfold replace. simpl. rewrite insert_spawned. same_config.
  Qed.

  Lemma round_last k :
    step (at_step k 7) (label_at k 7).1 (label_at k 7).2 (at_step (S k) 0).
  Proof.
    simpl. eapply step_eq.
    { eapply step_call with (signals := []) (rest := (k + 2, 0, 8)) (r := (S k, 1, 4));
        [reflexivity|rank_lia|rank_lia|constructor]. }
    simpl. rewrite <-app_assoc, <-!replicate_S_end. simpl. same_config.
  Qed.

  Lemma div_mod_8 k i : i < 8 → (8 * k + i) / 8 = k ∧ (8 * k + i) mod 8 = i.
  Proof.
    intros Hi. split.
    - rewrite Nat.mul_comm, Nat.div_add_l by lia. rewrite Nat.div_small by lia. lia.
    - rewrite Nat.mul_comm, Nat.add_comm, Nat.Div0.mod_add. by apply Nat.mod_small.
  Qed.

  Lemma split_time j : j = 8 * (j / 8) + j mod 8 ∧ j mod 8 < 8.
  Proof. split; [apply Nat.div_mod_eq|apply Nat.mod_upper_bound; lia]. Qed.

  Lemma configs_at k i : i < 8 → configs (8 * k + i) = at_step k i.
  Proof. intros Hi. unfold configs. by destruct (div_mod_8 k i Hi) as [-> ->]. Qed.

  Lemma labels_at k i : i < 8 → labels (8 * k + i) = label_at k i.
  Proof. intros Hi. unfold labels. by destruct (div_mod_8 k i Hi) as [-> ->]. Qed.

  Lemma counterexample_run : run lt rank_lt (λ _ _, True) configs labels.
  Proof.
    intros j. destruct (split_time j) as [Hj Hi].
    set (k := j / 8) in *. set (i := j mod 8) in *. clearbody k i. subst j.
    rewrite configs_at, labels_at by done.
    destruct (decide (i = 7)) as [->|Hne].
    - replace (S (8 * k + 7)) with (8 * S k + 0) by lia.
      rewrite configs_at by lia. apply round_last.
    - replace (S (8 * k + i)) with (8 * k + S i) by lia.
      rewrite configs_at by lia. apply round_step. lia.
  Qed.

  Lemma counterexample_fair : fair configs labels.
  Proof.
    intros j t (f & fs & owed & Ht). destruct (split_time j) as [Hj Hi].
    set (k := j / 8) in *. set (i := j mod 8) in *. clearbody k i. subst j.
    rewrite configs_at in Ht by done.
    destruct t as [|t].
    - exists (8 * S k + 0). split; [lia|]. by rewrite labels_at by lia.
    - destruct i as [|[|[|[|[|[|[|[|i]]]]]]]]; try lia; simpl in Ht.
      all: try (rewrite lookup_replicate in Ht; destruct Ht as [Ht _]; by injection Ht).
      all: rewrite lookup_spawned in Ht.
      all: destruct (decide (t < k)); [by injection Ht|].
      all: destruct (decide (t = k)) as [->|]; [|done].
      all: try (by injection Ht).
      + exists (8 * k + 5). split; [lia|]. by rewrite labels_at by lia.
      + exists (8 * k + 5). split; [lia|]. by rewrite labels_at by lia.
      + exists (8 * k + 5). split; [lia|]. by rewrite labels_at by lia.
      + exists (8 * k + 5). split; [lia|]. by rewrite labels_at by lia.
      + exists (8 * k + 6). split; [lia|]. by rewrite labels_at by lia.
  Qed.

  (** A turn waits on [s] only in round [s], before [s] is set. *)
  Lemma waits_in_round j s : (labels j).2 = Wait s → j / 8 = s ∧ (j mod 8 = 3 ∨ j mod 8 = 4).
  Proof.
    unfold labels. destruct (split_time j) as [_ Hi].
    destruct (j mod 8) as [|[|[|[|[|[|[|[|i]]]]]]]]; simpl; try lia;
      intros Hw; try discriminate; injection Hw as ->; lia.
  Qed.

  Lemma counterexample_visible : visible configs labels.
  Proof.
    intros s j _ Hno. apply Hno. exists (8 * s + 5). intros j' Hle Hw.
    destruct (waits_in_round j' s Hw) as [Hk Hi].
    destruct (split_time j') as [Hj' _]. lia.
  Qed.

  (** No turn waits on a signal that is set. *)
  Lemma counterexample_waits_unset j s :
    (labels j).2 = Wait s → s ∉ config_set (configs j).
  Proof.
    intros Hw. destruct (waits_in_round j s Hw) as [Hk Hi].
    unfold configs. rewrite Hk.
    assert (∀ k, s ∉ set_before k ↔ k ≤ s) as Hset.
    { induction k as [|k IH]; simpl; [split; [lia|set_solver]|].
      rewrite not_elem_of_cons, IH. lia. }
    destruct Hi as [-> | ->]; simpl; apply Hset; lia.
  Qed.
End run.

(** The rule as written admits a run that is fair, waits only on signals that
    are unset, and never ends. *)
Theorem rule_as_written_does_not_end :
  ∃ (configs : nat → config (Level := nat) (Rank := rank)) labels,
    configs 0 = initial ceiling0 (0, 1, 4) ∧ rank_lt (0, 1, 4) ceiling0 ∧
    run lt rank_lt (λ _ _, True) configs labels ∧
    fair configs labels ∧ visible configs labels ∧
    (∀ j s, (labels j).2 = Wait s → s ∉ config_set (configs j)).
Proof.
  exists configs, labels. split; [done|]. split; [unfold rank_lt; simpl; lia|].
  split; [apply counterexample_run|]. split; [apply counterexample_fair|].
  split; [apply counterexample_visible|apply counterexample_waits_unset].
Qed.
