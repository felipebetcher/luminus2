(* A step is taken only where a question asks for it.

   A value is made as written: `Value::made` takes no step. A step is the
   answer to `Unfold`, and `head` asks for steps until the value is a
   head. The alternative is to compute a value as far as it goes when it
   is made: every part stepped, then the whole. Here the two are compared
   on a language of four kinds: zero, a successor, a loop that steps to
   itself, and `Const a b`, which steps to `a` and never reads `b`.

   - `made_eagerly_never_answers`: computed as far as it goes when made,
     `Const Zero Loop` has no answer under any bound; asked for, its head
     is found in one step (`asked_answers`). The design's budget only
     refuses and every answer has a budget (`every_answer_has_a_budget`,
     `budget_only_refuses` in `../`). An engine that steps what nobody
     asked for refuses, at every budget, a program whose answer exists.
   - `made_eagerly_pays_the_unread_part`: where the unread part does end,
     computing it costs its steps (here m of them); asked for, the head
     costs one, whatever m is. The cost follows what is read, never what
     is around it.
   - `each_step_asked_is_needed`: the step taken where the head is asked
     is needed: what is asked is not a head before it.

   How far "least" holds. Over strategies that take a step either where
   it is asked or where the value is made: making computes what no
   question reads, and so is refused at every budget for some program and
   costs unboundedly more for others. That asking takes the fewest steps
   among every strategy of weak head reduction, with each step taken once
   where its value is shared (the answers to `Unfold` kept), is the
   optimality of call by need (Wadsworth 1971; Ariola, Felleisen,
   Maraist, Odersky and Wadler 1995): cited, not proved here. *)
From Stdlib Require Import Arith Lia.

Inductive tm := Zero | Succ (a : tm) | Loop | Const (a b : tm).

(* The one step a value takes at its head, where it takes one. *)
Definition step (t : tm) : option tm :=
  match t with Loop => Some Loop | Const a _ => Some a | _ => None end.

(* Asked for: steps at the head until a head, within `n` steps; the head
   and the steps taken. *)
Fixpoint asked (n : nat) (t : tm) : option (tm * nat) :=
  match step t with
  | None => Some (t, 0)
  | Some t' => match n with 0 => None | S n => option_map (fun '(h, k) => (h, S k)) (asked n t') end
  end.

(* Made eagerly: each part computed as far as it goes, then the whole,
   within `n` steps in all; the value and the steps taken. *)
Fixpoint made (n : nat) (t : tm) : option (tm * nat) :=
  match n with
  | 0 => None
  | S n =>
      match t with
      | Zero => Some (Zero, 0)
      | Succ a => option_map (fun '(v, k) => (Succ v, k)) (made n a)
      | Loop => option_map (fun '(v, k) => (v, S k)) (made n Loop)
      | Const a b =>
          match made n a, made n b with
          | Some (va, ka), Some (_, kb) => Some (va, S (ka + kb))
          | _, _ => None
          end
      end
  end.

Lemma made_loop n : made n Loop = None.
Proof. induction n; simpl; auto. rewrite IHn. auto. Qed.

Theorem made_eagerly_never_answers n : made n (Const Zero Loop) = None.
Proof. destruct n; simpl; auto. rewrite made_loop. destruct n; auto. Qed.

Theorem asked_answers n : asked (S n) (Const Zero Loop) = Some (Zero, 1).
Proof. destruct n; reflexivity. Qed.

(* A part that ends after `m` steps: `Const (Const (... Zero ...) Zero) Zero`. *)
Fixpoint ending (m : nat) : tm := match m with 0 => Zero | S m => Const (ending m) Zero end.

Lemma made_ending m n : m < n -> made n (ending m) = Some (Zero, m).
Proof.
  revert n. induction m as [|m IH]; intros n L; destruct n as [|n]; try lia; simpl; auto.
  rewrite IH by lia. destruct n; [lia |]. simpl. f_equal. f_equal. lia.
Qed.

Theorem made_eagerly_pays_the_unread_part m n : m < n ->
  made (S n) (Const Zero (ending m)) = Some (Zero, S m) /\ asked 1 (Const Zero (ending m)) = Some (Zero, 1).
Proof.
  intros L. split; [| reflexivity]. simpl. rewrite made_ending by auto. destruct n; [lia |]. simpl. auto.
Qed.

(* The step taken where the head is asked is needed: before it, what is
   asked is not a head. *)
Theorem each_step_asked_is_needed a b : step (Const a b) <> None.
Proof. discriminate. Qed.
