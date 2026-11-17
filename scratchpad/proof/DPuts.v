(* What a bracket may do to the scope, over the design: exactly what only
   adds knowledge (Exact.v's `puts_exact`). Design.v's `enter` acts on the
   scope as Model.v's does, so the theorem carries over through that
   equality. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Model Coverage Exact.
From Proof Require Design.
Import ListNotations.

Definition to_model (p : Design.put) : Model.put :=
  match p with
  | Design.Bind t => Bind t
  | Design.Define t v => Define t v
  | Design.Refine l v => Refine l v
  | Design.Context c v => Context c v
  end.

Definition bind_of (b : Design.binding) : binding := Binding (Design.type_ b) (Design.value b) (Design.known b).

Definition scope_model (s : Design.state) := map bind_of (Design.scope s).

Definition model_of (s : Design.state) : state := State [] 0 (scope_model s) [] [].

Lemma nth_map_bind l i : nth_error (map bind_of l) i = option_map bind_of (nth_error l i).
Proof. revert i. induction l; intros [|i]; simpl; auto. Qed.

Lemma set_nth_map l i b : Model.set_nth (map bind_of l) i (bind_of b) = map bind_of (Design.set_nth l i b).
Proof. revert i. induction l; intros [|i]; simpl; auto. f_equal. auto. Qed.

(* Entering a put moves the scope as the model's put moves it. *)
Theorem enter_agrees p s :
  match Design.enter p s, Model.enter (to_model p) (model_of s) with
  | Some s0, Some m0 => scope_model s0 = scope m0
  | None, None => True
  | _, _ => False
  end.
Proof.
  destruct p; simpl; unfold scope_model; simpl.
  - rewrite map_app. auto.
  - rewrite map_app. auto.
  - rewrite nth_map_bind. destruct (nth_error (Design.scope s) level) as [[t d [k|]]|]; simpl; auto.
    rewrite <- set_nth_map. auto.
  - auto.
Qed.

(* A put changes the scope only by adding knowledge; and the scopes a
   bracket can reach are exactly those that know more (Exact.v), now of
   the design's puts. *)
Theorem design_put_knows_more p s s0 :
  opens_or_refines (to_model p) -> Design.enter p s = Some s0 -> knows_more (scope_model s) (scope_model s0).
Proof.
  intros O E. pose proof (enter_agrees p s) as A. rewrite E in A.
  destruct (Model.enter (to_model p) (model_of s)) as [m0|] eqn:M; [| contradiction].
  rewrite A. apply (put_knows_more (to_model p) (model_of s) m0 O M).
Qed.
