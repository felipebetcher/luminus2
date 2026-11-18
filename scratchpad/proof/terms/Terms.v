(* What a kind of node gives the engine, and what the engine derives from it.

   A kind of node says, through its one function `map`, an outline (its
   kind and its data: the struct with its parts left out) and its parts in
   one order, each standing under some number of variables more than the
   node: `piece` under none, `under` under one, the item i of a `list`
   under i. Here that is `slots : outline -> list nat`, one number per
   part. The part a use computes on (`used`) is read only by `Least.v`.

   From that alone the engine derives, for every kind:
   - `eval`: what a term comes to in an environment. A part under no
     variable is evaluated; a part under k is kept with the environment
     (`Clo`). No step is taken: a step is a question (`Unfold`).
   - `quote`: a value read back at a depth. A closure is read back as its
     body with the environment read back put in for its variables
     (`inst`); `quote_closure` proves that this is the prototype's "give
     the closure fresh variables, evaluate, read back".
   - `alike`: two values compared part by part, each closure opened at
     the depth, each read through the cell it is.
   - `rewrite`: a term with each filled cell replaced by what fills it,
     read back at the depth of the mention.

   A cell is filled with a term at the depth it was made at (`content`,
   `depth`); a value is read back with its filled cells read through.

   Proved, for every signature:
   - `quote_eval_env`: reading back what a term comes to is the term with
     the environment, read back, put in for its variables.
   - `quote_eval_identity`: in the identity environment of a depth that
     covers the term, it is the term with its filled cells read through
     (`rewrite`); with no cell filled, the term itself (`quote_eval_empty`).
   - `quote_eval_quote`: evaluating a value read back gives a value with
     the same read-back.
   - `eval_quote_not_identity`: and not the same value, wherever a kind
     binds and a kind has no part.
   - `quote_closure`: the read-back of a closure is the prototype's.
   - `alike_quote`, `quote_alike`: two values are alike exactly where
     they read back to one term.

   What each rests on is stated where it is used: a value is read back
   where its variables are open (`below`); a closure's body mentions only
   cells made outside it; a cell holds a term over the variables open
   where it was made, and mentions no filled cell (the engine reads
   through as it fills).

   Time: `eval` is O(the parts outside binders); `quote` O(the term read
   back). *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.
Set Warnings "-register-all".

Section Terms.

(* ------------------------------------------------------------ signature *)

Variable outline : Type.
(* For each outline, the number of variables each part stands under. *)
Variable slots : outline -> list nat.

Inductive term : Type :=
  | Var (i : nat)
  | Hole (c : nat)
  | Node (o : outline) (parts : list term).

(* A value: a free variable by level, a cell read while empty, a node
   whose parts are values, a body under k variables with the values
   around it. *)
Inductive value : Type :=
  | Free (l : nat)
  | Empty (c : nat)
  | VNode (o : outline) (parts : list value)
  | Clo (k : nat) (env : list value) (body : term).

(* The depth each cell was made at, and what fills it. *)
Variable depth : nat -> nat.
Variable content : nat -> option term.

(* ------------------------------------------------------------ helpers *)

(* Each part with the number of variables it stands under. *)
Fixpoint along {X A : Type} (f : nat -> X -> A) (xs : list X) (bs : list nat) : list A :=
  match xs with
  | [] => []
  | x :: rest => f (hd 0 bs) x :: along f rest (tl bs)
  end.

Fixpoint all (l : list Prop) : Prop :=
  match l with [] => True | p :: rest => p /\ all rest end.

Lemma along_ext {X A} (f g : nat -> X -> A) (P : nat -> X -> Prop) xs bs :
  all (along P xs bs) -> Forall (fun x => forall b, P b x -> f b x = g b x) xs ->
  along f xs bs = along g xs bs.
Proof.
  revert bs. induction xs as [|x xs IH]; intros bs H F; simpl in *; auto.
  inversion F; subst. destruct H. f_equal; auto.
Qed.

Lemma along_ext_free {X A} (f g : nat -> X -> A) xs bs :
  Forall (fun x => forall b, f b x = g b x) xs -> along f xs bs = along g xs bs.
Proof.
  revert bs. induction xs as [|x xs IH]; intros bs F; simpl; auto.
  inversion F; subst. f_equal; auto.
Qed.

Lemma along_along {X A B} (f : nat -> A -> B) (g : nat -> X -> A) xs bs :
  along f (along g xs bs) bs = along (fun b x => f b (g b x)) xs bs.
Proof. revert bs. induction xs; intros; simpl; f_equal; auto. Qed.

Lemma map_along {X A B} (f : A -> B) (g : nat -> X -> A) xs bs :
  map f (along g xs bs) = along (fun b x => f (g b x)) xs bs.
Proof. revert bs. induction xs; intros; simpl; f_equal; auto. Qed.

Lemma along_map {X A B} (f : nat -> A -> B) (g : X -> A) xs bs :
  along f (map g xs) bs = along (fun b x => f b (g x)) xs bs.
Proof. revert bs. induction xs; intros; simpl; f_equal; auto. Qed.

Lemma map_is_along {X A} (f : X -> A) xs bs : map f xs = along (fun _ x => f x) xs bs.
Proof. revert bs. induction xs; intros; simpl; f_equal; auto. Qed.

Lemma all_along_map {X} (P : nat -> X -> Prop) (Q : X -> Prop) xs bs :
  all (along P xs bs) -> Forall (fun x => forall b, P b x -> Q x) xs -> Forall Q xs.
Proof.
  revert bs. induction xs as [|x xs IH]; intros bs H F; simpl in *; auto.
  inversion F; subst. destruct H. constructor; eauto.
Qed.

Lemma all_along_impl {X} (P Q : nat -> X -> Prop) xs bs :
  all (along P xs bs) -> Forall (fun x => forall b, P b x -> Q b x) xs -> all (along Q xs bs).
Proof.
  revert bs. induction xs as [|x xs IH]; intros bs H F; simpl in *; auto.
  inversion F; subst. destruct H. split; eauto.
Qed.

Lemma all_along_forall {X} (P : nat -> X -> Prop) xs bs :
  Forall (fun x => forall b, P b x) xs -> all (along P xs bs).
Proof.
  revert bs. induction xs as [|x xs IH]; intros bs F; simpl; auto.
  inversion F; subst. split; auto.
Qed.

Lemma Forall_along {X A} (P : nat -> X -> Prop) (Q : A -> Prop) (f : nat -> X -> A) xs bs :
  all (along P xs bs) -> Forall (fun x => forall b, P b x -> Q (f b x)) xs -> Forall Q (along f xs bs).
Proof.
  revert bs. induction xs as [|x xs IH]; intros bs H F; simpl in *; auto.
  inversion F; subst. destruct H. constructor; auto.
Qed.

Lemma all_along_map_in {X A} (P : nat -> A -> Prop) (g : X -> A) xs bs :
  all (along P (map g xs) bs) = all (along (fun b x => P b (g x)) xs bs).
Proof. rewrite along_map. reflexivity. Qed.

Lemma all_map {X} (P : X -> Prop) xs : all (map P xs) <-> Forall P xs.
Proof.
  induction xs; simpl; split; intros H; auto.
  - destruct H. constructor; tauto.
  - inversion H; subst. tauto.
Qed.

Section TermInd.
Variable P : term -> Prop.
Hypothesis var_case : forall i, P (Var i).
Hypothesis hole_case : forall c, P (Hole c).
Hypothesis node_case : forall o ps, Forall P ps -> P (Node o ps).
Fixpoint term_ind' (t : term) : P t :=
  match t with
  | Var i => var_case i
  | Hole c => hole_case c
  | Node o ps => node_case o ps ((fix go (ps : list term) : Forall P ps :=
       match ps with [] => Forall_nil P | p :: rest => Forall_cons p (term_ind' p) (go rest) end) ps)
  end.
End TermInd.

Section ValueInd.
Variable P : value -> Prop.
Hypothesis free_case : forall l, P (Free l).
Hypothesis empty_case : forall c, P (Empty c).
Hypothesis node_case : forall o ps, Forall P ps -> P (VNode o ps).
Hypothesis clo_case : forall k env t, Forall P env -> P (Clo k env t).
Fixpoint value_ind' (v : value) : P v :=
  let fix go (vs : list value) : Forall P vs :=
    match vs with [] => Forall_nil P | w :: rest => Forall_cons w (value_ind' w) (go rest) end in
  match v with
  | Free l => free_case l
  | Empty c => empty_case c
  | VNode o ps => node_case o ps (go ps)
  | Clo k env t => clo_case k env t (go env)
  end.
End ValueInd.

(* ------------------------------------------------------------ terms *)

(* The variables at or past `c` moved out by `k`. *)
Fixpoint shift (c k : nat) (t : term) : term :=
  match t with
  | Var i => if i <? c then Var i else Var (i + k)
  | Hole h => Hole h
  | Node o ps => Node o (along (fun b p => shift (c + b) k p) ps (slots o))
  end.

(* The variables a term mentions are fewer than `n`. *)
Fixpoint scoped (n : nat) (t : term) : Prop :=
  match t with
  | Var i => i < n
  | Hole _ => True
  | Node o ps => all (along (fun b p => scoped (n + b) p) ps (slots o))
  end.

(* Every cell a term mentions was made at a depth of at most `d`. *)
Fixpoint cells_within (d : nat) (t : term) : Prop :=
  match t with
  | Var _ => True
  | Hole c => depth c <= d
  | Node o ps => all (map (cells_within d) ps)
  end.

(* A term that mentions no filled cell. *)
Fixpoint unfilled (t : term) : Prop :=
  match t with
  | Var _ => True
  | Hole c => content c = None
  | Node o ps => all (map unfilled ps)
  end.

(* A filled cell, read at a depth: its content, moved out by the
   variables opened since it was made. *)
Definition read_at (d c : nat) : term :=
  match content c with Some u => shift 0 (d - depth c) u | None => Hole c end.

(* The variables at or past `n` given the terms of `s`, the first for the
   variable `n`; under the `n` variables, each filled cell read through,
   at the depth `d` the substitution is read at. *)
Fixpoint inst (d n : nat) (s : list term) (t : term) : term :=
  match t with
  | Var i => if i <? n then Var i else shift 0 n (nth (i - n) s (Hole 0))
  | Hole c => read_at (d + n) c
  | Node o ps => Node o (along (fun b p => inst d (n + b) s p) ps (slots o))
  end.

(* `rewrite` of the prototype, with each filled cell read back at the
   depth of the mention. *)
Fixpoint rewrite (m : nat) (t : term) : term :=
  match t with
  | Var i => Var i
  | Hole c => read_at m c
  | Node o ps => Node o (along (fun b p => rewrite (m + b) p) ps (slots o))
  end.

(* ------------------------------------------------------------ values *)

Fixpoint eval (env : list value) (t : term) : value :=
  match t with
  | Var i => nth i env (Empty 0)
  | Hole c => Empty c
  | Node o ps => VNode o (along (fun b p => match b with 0 => eval env p | S _ => Clo b env p end) ps (slots o))
  end.

Fixpoint quote (d : nat) (v : value) : term :=
  match v with
  | Free l => Var (d - S l)
  | Empty c => read_at d c
  | VNode o ps => Node o (map (quote d) ps)
  | Clo k env t => inst d k (map (quote d) env) t
  end.

(* How many variables a value stands under: a closure's, or none. *)
Definition bind (v : value) : nat := match v with Clo k _ _ => k | _ => 0 end.

(* A value whose variables and cells are open at depth `d`, each closure
   standing where its kind puts a part under as many variables. *)
Fixpoint below (d : nat) (v : value) : Prop :=
  match v with
  | Free l => l < d
  | Empty c => depth c <= d
  | VNode o ps => all (along (fun b p => bind p = b /\ below d p) ps (slots o))
  | Clo k env t => all (map (fun e => bind e = 0 /\ below d e) env) /\ scoped (k + length env) t /\ cells_within d t /\ 0 < k
  end.

(* The identity environment of a depth: each variable its own free
   variable, the innermost first. *)
Definition ids (d : nat) : list value := map (fun i => Free (d - S i)) (seq 0 d).
(* The variables opened above a depth `d`, `k` of them. *)
Definition frees (d k : nat) : list value := map (fun i => Free (d + k - S i)) (seq 0 k).

(* ------------------------------------------------------------ shifting *)

Lemma shift_zero c t : shift c 0 t = t.
Proof.
  revert c. induction t as [i|h|o ps IH] using term_ind'; intros c; simpl.
  - destruct (i <? c); f_equal; lia.
  - auto.
  - f_equal. rewrite (along_ext_free _ (fun _ p => p)).
    + clear IH. generalize (slots o). induction ps; intros; simpl; f_equal; auto.
    + eapply Forall_impl; [| exact IH]. simpl. auto.
Qed.

(* Moving out what was moved out past the cutoff. *)
Lemma shift_shift c x k b u : c <= x -> shift (c + b) k (shift b x u) = shift b (x + k) u.
Proof.
  intros cx. revert b. induction u as [i|h|o ps IH] using term_ind'; intros b; simpl.
  - destruct (i <? b) eqn:E; simpl.
    + apply Nat.ltb_lt in E. replace (i <? c + b) with true by (symmetry; apply Nat.ltb_lt; lia). auto.
    + apply Nat.ltb_ge in E. replace (i + x <? c + b) with false by (symmetry; apply Nat.ltb_ge; lia). f_equal. lia.
  - auto.
  - f_equal. rewrite along_along. apply along_ext_free.
    eapply Forall_impl; [| exact IH]. simpl. intros p H b'. rewrite <- Nat.add_assoc. apply H.
Qed.

Lemma shift_add k m u : shift 0 m (shift 0 k u) = shift 0 (k + m) u.
Proof. apply (shift_shift 0 k m 0 u). lia. Qed.

Lemma shift_past c x k u : c <= x -> shift c k (shift 0 x u) = shift 0 (x + k) u.
Proof. intros H. pose proof (shift_shift c x k 0 u H) as E. rewrite Nat.add_0_r in E. auto. Qed.

Lemma read_at_none d c : content c = None -> read_at d c = Hole c.
Proof. unfold read_at. intros ->. auto. Qed.

(* ------------------------------------------------------------ reading back what was evaluated *)

Lemma nth_map_in {X A} (f : X -> A) l i x a : i < length l -> nth i (map f l) a = f (nth i l x).
Proof. intros H. rewrite (nth_indep _ a (f x)) by (rewrite length_map; auto). apply map_nth. Qed.

Theorem quote_eval_env d env t :
  scoped (length env) t -> quote d (eval env t) = inst d 0 (map (quote d) env) t.
Proof.
  revert env. induction t as [i|h|o ps IH] using term_ind'; intros env S; simpl in *.
  - rewrite shift_zero, Nat.sub_0_r. symmetry. apply nth_map_in. auto.
  - auto.
  - f_equal. rewrite map_along. eapply along_ext; [exact S |].
    eapply Forall_impl; [| exact IH]. simpl. intros p H b Sb.
    destruct b; simpl; auto. apply H. rewrite Nat.add_0_r in Sb. auto.
Qed.

Lemma map_quote_ids d : map (quote d) (ids d) = map Var (seq 0 d).
Proof.
  unfold ids. rewrite map_map. apply map_ext_in. intros i H. apply in_seq in H. simpl. f_equal. lia.
Qed.

Lemma length_ids d : length (ids d) = d.
Proof. unfold ids. rewrite length_map, length_seq. auto. Qed.

Lemma nth_vars i k a : i < k -> nth i (map Var (seq 0 k)) a = Var i.
Proof.
  intros H. rewrite (nth_indep _ a (Var 0)) by (rewrite length_map, length_seq; auto).
  rewrite map_nth, seq_nth by auto. auto.
Qed.

Lemma inst_identity d t : forall n, scoped (n + d) t -> inst d n (map Var (seq 0 d)) t = rewrite (d + n) t.
Proof.
  induction t as [i|h|o ps IH] using term_ind'; intros n S; simpl in *.
  - destruct (i <? n) eqn:E; auto. apply Nat.ltb_ge in E.
    rewrite nth_vars by lia. simpl. replace (i - n <? 0) with false by auto. f_equal. lia.
  - auto.
  - f_equal. eapply along_ext; [exact S |].
    eapply Forall_impl; [| exact IH]. simpl. intros p H b Sb. rewrite H.
    + f_equal. lia.
    + replace (n + b + d) with (n + d + b) by lia. auto.
Qed.

(* In the identity environment, reading back what a term comes to is the
   term with its filled cells read through. *)
Theorem quote_eval_identity d t : scoped d t -> quote d (eval (ids d) t) = rewrite d t.
Proof.
  intros S. rewrite quote_eval_env by (rewrite length_ids; auto).
  rewrite map_quote_ids, inst_identity by auto. f_equal. lia.
Qed.

Lemma rewrite_unfilled m t : unfilled t -> rewrite m t = t.
Proof.
  revert m. induction t as [i|h|o ps IH] using term_ind'; intros m U; simpl in *; auto.
  - apply read_at_none. auto.
  - f_equal. apply all_map in U. transitivity (along (fun _ p => p) ps (slots o)).
    + apply along_ext_free. rewrite Forall_forall in *. intros p I b. apply IH; auto.
    + clear. generalize (slots o). induction ps; intros; simpl; f_equal; auto.
Qed.

Corollary quote_eval_empty d t : scoped d t -> unfilled t -> quote d (eval (ids d) t) = t.
Proof. intros S U. rewrite quote_eval_identity, rewrite_unfilled; auto. Qed.

(* ------------------------------------------------------------ deeper *)

Lemma read_at_deeper d k c : depth c <= d -> read_at (d + k) c = shift 0 k (read_at d c).
Proof.
  intros H. unfold read_at. destruct (content c); auto.
  rewrite shift_add. f_equal. lia.
Qed.

(* Moving out the read-back of a substitution moves out what it puts in. *)
Lemma shift_inst d k s t : cells_within d t ->
  forall m, shift m k (inst d m s t) = inst (d + k) m (map (shift 0 k) s) t.
Proof.
  induction t as [i|h|o ps IH] using term_ind'; intros C m; simpl in *.
  - destruct (i <? m) eqn:E; simpl.
    + rewrite E. auto.
    + rewrite (shift_past m m k) by lia.
      change (Hole 0) with (shift 0 k (Hole 0)) at 2. rewrite map_nth, shift_add.
      f_equal. lia.
  - unfold read_at. destruct (content h); auto.
    rewrite (shift_past m (d + m - depth h) k) by lia. f_equal. lia.
  - f_equal. rewrite along_along. apply along_ext_free. apply all_map in C.
    rewrite Forall_forall in *. intros p I b. apply IH; auto.
Qed.

(* A value read back deeper is the term read back, moved out. *)
Theorem quote_deeper d k v : below d v -> quote (d + k) v = shift (bind v) k (quote d v).
Proof.
  revert d. induction v as [l|c|o ps IH|k' env t IH] using value_ind'; intros d B; simpl in *.
  - f_equal. lia.
  - apply read_at_deeper. auto.
  - f_equal. rewrite along_map. rewrite (map_is_along (quote (d + k)) ps (slots o)).
    eapply along_ext; [exact B |].
    eapply Forall_impl; [| exact IH]. simpl. intros p H b [E Bp]. rewrite H by auto. rewrite E. auto.
  - destruct B as [Be [_ [C _]]]. rewrite shift_inst by auto. f_equal.
    rewrite map_map. apply all_map in Be. apply map_ext_in. intros e I.
    rewrite Forall_forall in IH, Be. destruct (Be e I) as [E B']. rewrite IH by auto. rewrite E. auto.
Qed.

(* The variables of a closure, read back as the first, and what is
   around it moved out past them. *)
Lemma inst_opened d k s t : forall n,
  inst (d + k) n (map Var (seq 0 k) ++ map (shift 0 k) s) t = inst d (n + k) s t.
Proof.
  induction t as [i|h|o ps IH] using term_ind'; intros n; simpl.
  - destruct (i <? n) eqn:E.
    + apply Nat.ltb_lt in E. replace (i <? n + k) with true by (symmetry; apply Nat.ltb_lt; lia). auto.
    + apply Nat.ltb_ge in E. destruct (i <? n + k) eqn:F.
      * apply Nat.ltb_lt in F. rewrite app_nth1 by (rewrite length_map, length_seq; lia).
        rewrite nth_vars by lia. simpl. f_equal. lia.
      * apply Nat.ltb_ge in F. rewrite app_nth2 by (rewrite length_map, length_seq; lia).
        rewrite length_map, length_seq. change (Hole 0) with (shift 0 k (Hole 0)) at 1.
        rewrite map_nth, shift_add. f_equal; [lia | f_equal; lia].
  - replace (d + k + n) with (d + (n + k)) by lia. auto.
  - f_equal. apply along_ext_free. rewrite Forall_forall in *. intros p I b.
    rewrite IH by auto. f_equal. lia.
Qed.

Lemma map_quote_frees d k : map (quote (d + k)) (frees d k) = map Var (seq 0 k).
Proof.
  unfold frees. rewrite map_map. apply map_ext_in. intros i H. apply in_seq in H. simpl. f_equal. lia.
Qed.

Lemma length_frees d k : length (frees d k) = k.
Proof. unfold frees. rewrite length_map, length_seq. auto. Qed.

(* The read-back of a closure is the prototype's: the closure given fresh
   variables above the depth, evaluated, read back there. *)
Theorem quote_closure d k env t : below d (Clo k env t) ->
  quote (d + k) (eval (frees d k ++ env) t) = quote d (Clo k env t).
Proof.
  intros [Be [S [C _]]]. rewrite quote_eval_env by (rewrite length_app, length_frees; auto).
  rewrite map_app, map_quote_frees. simpl.
  replace (map (quote (d + k)) env) with (map (shift 0 k) (map (quote d) env)).
  - rewrite inst_opened. auto.
  - rewrite map_map. apply all_map in Be. apply map_ext_in. intros e I.
    rewrite Forall_forall in Be. destruct (Be e I) as [E B']. rewrite quote_deeper by auto. rewrite E. auto.
Qed.

(* ------------------------------------------------------------ evaluating what was read back *)

Lemma scoped_shift t : forall c n k, scoped (c + n) t -> scoped (c + n + k) (shift c k t).
Proof.
  induction t as [i|h|o ps IH] using term_ind'; intros c n k S; simpl in *; auto.
  - destruct (i <? c) eqn:E; simpl; [apply Nat.ltb_lt in E |]; lia.
  - rewrite along_along. eapply all_along_impl; [exact S |].
    rewrite Forall_forall in *. intros p I b Sp.
    replace (c + n + k + b) with ((c + b) + n + k) by lia. apply IH; auto.
    replace (c + b + n) with (c + n + b) by lia. auto.
Qed.

Lemma scoped_mono t : forall n m, n <= m -> scoped n t -> scoped m t.
Proof.
  induction t as [i|h|o ps IH] using term_ind'; intros n m L S; simpl in *; auto.
  - lia.
  - eapply all_along_impl; [exact S |]. rewrite Forall_forall in *. intros p I b Sp.
    eapply IH; [auto | | exact Sp]. lia.
Qed.

Lemma scoped_read_at d c :
  (forall c u, content c = Some u -> scoped (depth c) u) -> depth c <= d -> scoped d (read_at d c).
Proof.
  intros W L. unfold read_at. destruct (content c) eqn:E; simpl; auto.
  pose proof (scoped_shift t 0 (depth c) (d - depth c) (W _ _ E)). simpl in H.
  replace (depth c + (d - depth c)) with d in H by lia. auto.
Qed.

Lemma scoped_inst d s t : Forall (scoped d) s ->
  (forall c u, content c = Some u -> scoped (depth c) u) -> cells_within d t ->
  forall n, scoped (d + n) (inst d n s t).
Proof.
  intros Ss W. induction t as [i|h|o ps IH] using term_ind'; intros C n; simpl in *.
  - destruct (i <? n) eqn:E; simpl; [apply Nat.ltb_lt in E; lia |].
    destruct (nth_in_or_default (i - n) s (Hole 0)) as [I | ->].
    + rewrite Forall_forall in Ss. pose proof (scoped_shift _ 0 d n (Ss _ I)). simpl in H.
      replace (d + n) with (0 + d + n) by lia. auto.
    + simpl. auto.
  - apply scoped_read_at; auto. lia.
  - rewrite along_along. apply all_map in C. apply all_along_forall.
    rewrite Forall_forall in *. intros p I b. rewrite <- Nat.add_assoc. apply IH; auto.
Qed.

Lemma unfilled_shift u : forall c k, unfilled u -> unfilled (shift c k u).
Proof.
  induction u as [i|h|o ps IH] using term_ind'; intros c k U; simpl in *; auto.
  - destruct (i <? c); simpl; auto.
  - apply all_map in U. apply all_map. clear - IH U. generalize (slots o).
    induction ps as [|p ps IHp]; intros bs; simpl; auto. inversion IH; inversion U; subst. constructor; auto.
Qed.

(* A cell holds a term over the variables open where it was made, which
   mentions only cells made no deeper (the prototype's reach check) and no
   filled cell (the engine reads through as it fills). *)
Hypothesis content_wf : forall c u, content c = Some u ->
  scoped (depth c) u /\ unfilled u /\ cells_within (depth c) u.

Lemma unfilled_read_at d c : unfilled (read_at d c).
Proof.
  unfold read_at. destruct (content c) eqn:E; simpl; auto.
  apply unfilled_shift. apply (proj1 (proj2 (content_wf c t E))).
Qed.

Lemma unfilled_inst d s t : Forall unfilled s ->
  forall n, scoped (n + length s) t -> unfilled (inst d n s t).
Proof.
  intros Us. induction t as [i|h|o ps IH] using term_ind'; intros n S; simpl in *.
  - destruct (i <? n) eqn:E; simpl; auto. apply Nat.ltb_ge in E.
    apply unfilled_shift. rewrite Forall_forall in Us. apply Us. apply nth_In. lia.
  - apply unfilled_read_at.
  - apply all_map. eapply Forall_along; [exact S |].
    rewrite Forall_forall in *. intros p I b Sp. apply IH; auto.
    replace (n + b + length s) with (n + length s + b) by lia. auto.
Qed.

Lemma quote_fits d v : below d v ->
  unfilled (quote d v) /\ scoped (d + bind v) (quote d v).
Proof.
  revert d. induction v as [l|c|o ps IH|k env t IH] using value_ind'; intros d B; simpl in *.
  - split; auto. lia.
  - split; [apply unfilled_read_at |]. rewrite Nat.add_0_r. apply scoped_read_at; auto.
    intros c' u E. apply (proj1 (content_wf c' u E)).
  - split.
    + apply all_map. apply Forall_map. eapply all_along_map; [exact B |].
      eapply Forall_impl; [| exact IH]. simpl. intros p H b [_ Bp]. apply H. auto.
    + rewrite Nat.add_0_r. rewrite (map_is_along (quote d) ps (slots o)), along_along.
      eapply all_along_impl; [exact B |].
      eapply Forall_impl; [| exact IH]. simpl. intros p H b [E Bp]. rewrite <- E. apply H. auto.
  - destruct B as [Be [S [C _]]]. apply all_map in Be.
    assert (Fe : Forall (fun e => unfilled (quote d e) /\ scoped d (quote d e)) env).
    { rewrite Forall_forall in *. intros e I. destruct (Be e I) as [E B']. destruct (IH e I d B') as [U S'].
      rewrite E, Nat.add_0_r in S'. auto. }
    split.
    + apply unfilled_inst.
      * rewrite Forall_forall in *. intros x I. apply in_map_iff in I. destruct I as [e [<- I]]. apply Fe. auto.
      * rewrite length_map. auto.
    + apply scoped_inst; auto.
      * rewrite Forall_forall in *. intros x I. apply in_map_iff in I. destruct I as [e [<- I]]. apply Fe. auto.
      * intros c' u E. apply (proj1 (content_wf c' u E)).
Qed.

(* Evaluating a value read back gives a value with the same read-back. *)
Theorem quote_eval_quote d v : bind v = 0 -> below d v ->
  quote d (eval (ids d) (quote d v)) = quote d v.
Proof.
  intros Z B. destruct (quote_fits d v B) as [U S]. rewrite Z, Nat.add_0_r in S.
  rewrite quote_eval_identity by auto. apply rewrite_unfilled. auto.
Qed.



(* Not the same value: a closure whose environment holds a value its body
   mentions reads back as the body with that value put in, which
   evaluates to a closure with another environment. So `eval (quote v) = v`
   is false of handles; it holds up to read-back (`quote_eval_quote`). *)
Theorem eval_quote_not_identity o z : slots o = [1] -> slots z = [] ->
  exists v, bind v = 0 /\ below 0 v /\ eval (ids 0) (quote 0 v) <> v /\
            quote 0 (eval (ids 0) (quote 0 v)) = quote 0 v.
Proof.
  intros So Sz. set (v := VNode o [Clo 1 [VNode z []] (Var 1)]).
  assert (B : below 0 v).
  { unfold v. cbn. rewrite So. cbn. repeat split; auto. }
  exists v. split; [reflexivity |]. split; [exact B |]. split.
  - unfold v. intros E. cbn in E. rewrite So in E. cbn in E. congruence.
  - apply quote_eval_quote; auto.
Qed.

(* ------------------------------------------------------------ comparing part by part *)

(* The engine's comparison with no rule: the same free variable, the same
   empty cell, the same outline with parts alike, two closures alike once
   opened at the depth; a filled cell is read through first. *)
Inductive alike : nat -> value -> value -> Prop :=
  | alike_free d l : alike d (Free l) (Free l)
  | alike_empty d c : content c = None -> alike d (Empty c) (Empty c)
  | alike_node d o ps qs : alikes d ps qs -> alike d (VNode o ps) (VNode o qs)
  | alike_closure d k e t e' t' :
      alike (d + k) (eval (frees d k ++ e) t) (eval (frees d k ++ e') t') -> alike d (Clo k e t) (Clo k e' t')
  | alike_left d c u w : content c = Some u -> alike d (eval (ids (depth c)) u) w -> alike d (Empty c) w
  | alike_right d c u v : content c = Some u -> alike d v (eval (ids (depth c)) u) -> alike d v (Empty c)
with alikes : nat -> list value -> list value -> Prop :=
  | alikes_nil d : alikes d [] []
  | alikes_cons d v w vs ws : alike d v w -> alikes d vs ws -> alikes d (v :: vs) (w :: ws).

Scheme alike_mut := Induction for alike Sort Prop with alikes_mut := Induction for alikes Sort Prop.

Lemma cells_within_mono t : forall d d', d <= d' -> cells_within d t -> cells_within d' t.
Proof.
  induction t as [i|h|o ps IH] using term_ind'; intros d d' L C; simpl in *; auto.
  - lia.
  - apply all_map in C. apply all_map. rewrite Forall_forall in *. intros p I. eapply IH; eauto.
Qed.

Lemma below_mono v : forall d d', d <= d' -> below d v -> below d' v.
Proof.
  induction v as [l|c|o ps IH|k env t IH] using value_ind'; intros d d' L B; simpl in *.
  - lia.
  - lia.
  - eapply all_along_impl; [exact B |]. rewrite Forall_forall in *. intros p I b [E Bp]. split; eauto.
  - destruct B as [Be [S [C K]]]. split; [| split; [auto | split; [eapply cells_within_mono; eauto | auto]]].
    apply all_map in Be. apply all_map. rewrite Forall_forall in *. intros e I. destruct (Be e I). split; eauto.
Qed.

Lemma below_eval d env t :
  Forall (fun e => bind e = 0 /\ below d e) env -> scoped (length env) t -> cells_within d t ->
  bind (eval env t) = 0 /\ below d (eval env t).
Proof.
  intros Be. revert env Be. induction t as [i|h|o ps IH] using term_ind'; intros env Be S C; simpl in *.
  - rewrite Forall_forall in Be. apply Be. apply nth_In. auto.
  - split; auto.
  - split; auto. apply all_map in C. rewrite along_along.
    eapply all_along_impl; [exact S |]. rewrite Forall_forall in IH, C. apply Forall_forall. intros p I b Sp.
    destruct b as [|b]; simpl.
    + rewrite Nat.add_0_r in Sp. apply (IH p I env); auto.
    + split; auto. split; [apply all_map; auto |]. split; [eapply scoped_mono; [| exact Sp]; lia | split; [auto | lia]].
Qed.

Lemma ids_below d : Forall (fun e => bind e = 0 /\ below d e) (ids d).
Proof.
  unfold ids. apply Forall_map. apply Forall_forall. intros i I. apply in_seq in I. simpl. split; auto. lia.
Qed.

Lemma frees_below d k : Forall (fun e => bind e = 0 /\ below (d + k) e) (frees d k).
Proof.
  unfold frees. apply Forall_map. apply Forall_forall. intros i I. apply in_seq in I. simpl. split; auto. lia.
Qed.

Lemma content_below c u : content c = Some u ->
  bind (eval (ids (depth c)) u) = 0 /\ below (depth c) (eval (ids (depth c)) u).
Proof.
  intros E. destruct (content_wf c u E) as [S [_ C]].
  apply below_eval; [apply ids_below | rewrite length_ids |]; auto.
Qed.

(* Reading a filled cell through and reading back gives what the cell
   holds, read at the depth. *)
Lemma quote_force d c u : content c = Some u -> depth c <= d ->
  quote d (eval (ids (depth c)) u) = read_at d c.
Proof.
  intros E L. destruct (content_wf c u E) as [S [U _]]. destruct (content_below c u E) as [Z B].
  replace d with (depth c + (d - depth c)) at 1 by lia.
  rewrite quote_deeper, Z by auto. rewrite quote_eval_identity, rewrite_unfilled by auto.
  unfold read_at. rewrite E. auto.
Qed.

Lemma below_opened d k e t : below d (Clo k e t) ->
  bind (eval (frees d k ++ e) t) = 0 /\ below (d + k) (eval (frees d k ++ e) t).
Proof.
  intros [Be [S [C K]]]. apply below_eval.
  - apply Forall_app. split; [apply frees_below |]. apply all_map in Be.
    eapply Forall_impl; [| exact Be]. simpl. intros x [Z B]. split; auto. eapply below_mono; [| exact B]. lia.
  - rewrite length_app, length_frees. auto.
  - eapply cells_within_mono; [| exact C]. lia.
Qed.

(* Two values the comparison finds alike read back to one term. *)
Theorem alike_quote d v w : alike d v w -> below d v -> below d w -> quote d v = quote d w.
Proof.
  intros A. revert A.
  apply (alike_mut
    (fun d v w _ => below d v -> below d w -> quote d v = quote d w)
    (fun d vs ws _ => forall bs, all (along (fun b p => bind p = b /\ below d p) vs bs) ->
       all (along (fun b p => bind p = b /\ below d p) ws bs) -> map (quote d) vs = map (quote d) ws)).
  - intros d' l B1 B2. auto.
  - intros d' c Ec B1 B2. auto.
  - intros d' o ps qs A IH B1 B2. simpl in *. f_equal. eauto.
  - intros d' k e t e' t' A IH B1 B2.
    rewrite <- (quote_closure d' k e t), <- (quote_closure d' k e' t') by auto.
    apply IH; apply below_opened; auto.
  - intros d' c u w' Ec A IH B1 B2. simpl in B1. change (quote d' (Empty c)) with (read_at d' c).
    rewrite <- quote_force with (u := u) by auto. destruct (content_below c u Ec). apply IH; auto.
    eapply below_mono; [| eauto]. auto.
  - intros d' c u v' Ec A IH B1 B2. simpl in B2. change (quote d' (Empty c)) with (read_at d' c).
    rewrite <- quote_force with (u := u) by auto. destruct (content_below c u Ec). apply IH; auto.
    eapply below_mono; [| eauto]. auto.
  - intros d' bs B1 B2. auto.
  - intros d' v' w' vs ws A IH As IHs bs B1 B2. simpl in *.
    destruct B1 as [[_ Bv] Bvs]. destruct B2 as [[_ Bw] Bws]. f_equal; eauto.
Qed.

(* ------------------------------------------------------------ the converse *)

Fixpoint tsize (t : term) : nat :=
  match t with Var _ | Hole _ => 1 | Node _ ps => S (list_sum (map tsize ps)) end.

Lemma tsize_pos t : 1 <= tsize t.
Proof. destruct t; simpl; lia. Qed.

Lemma tsize_part p ps : In p ps -> tsize p <= list_sum (map tsize ps).
Proof.
  induction ps as [|q ps IH]; simpl; [tauto |]. intros [<- | I]; [lia |]. specialize (IH I). lia.
Qed.

(* A value that is not a filled cell. *)
Definition settled (v : value) : Prop := match v with Empty c => content c = None | _ => True end.

Lemma settled_eval env t : Forall settled env -> scoped (length env) t -> unfilled t -> settled (eval env t).
Proof.
  intros Se S U. destruct t as [i|h|o ps]; simpl in *; auto.
  rewrite Forall_forall in Se. apply Se. apply nth_In. auto.
Qed.

Lemma settle d x : bind x = 0 -> below d x -> exists x',
  bind x' = 0 /\ below d x' /\ quote d x' = quote d x /\ settled x' /\
  (forall y, alike d x' y -> alike d x y) /\ (forall y, alike d y x' -> alike d y x).
Proof.
  intros Z B.
  assert (Same : settled x -> exists x', bind x' = 0 /\ below d x' /\ quote d x' = quote d x /\ settled x' /\
    (forall y, alike d x' y -> alike d x y) /\ (forall y, alike d y x' -> alike d y x)).
  { intros Sx. exists x. repeat split; auto. }
  destruct x as [l|c|o ps|k e t]; try (apply Same; exact I).
  destruct (content c) as [u|] eqn:E; [| apply Same; exact E].
  exists (eval (ids (depth c)) u). destruct (content_below c u E) as [Z' B']. destruct (content_wf c u E) as [S [U _]].
  simpl in B. split; [auto |]. split; [eapply below_mono; eauto |]. split.
  - rewrite quote_force by auto. auto.
  - split; [| split; intros y A; [eapply alike_left | eapply alike_right]; eauto].
    apply settled_eval; auto.
    + unfold ids. apply Forall_map. apply Forall_forall. simpl. auto.
    + rewrite length_ids. auto.
Qed.

Lemma quote_alike_n n : forall d v w, tsize (quote d v) <= n -> bind v = 0 -> bind w = 0 ->
  below d v -> below d w -> quote d v = quote d w -> alike d v w.
Proof.
  induction n as [|n IHn]; intros d v w Sz Zv Zw Bv Bw E.
  { pose proof (tsize_pos (quote d v)). lia. }
  destruct (settle d v Zv Bv) as [v' [Zv' [Bv' [Ev [Sv [Lv _]]]]]].
  destruct (settle d w Zw Bw) as [w' [Zw' [Bw' [Ew [Sw [_ Rw]]]]]].
  apply Lv, Rw. rewrite <- Ev in Sz. rewrite <- Ev, <- Ew in E. clear v w Zv Zw Bv Bw Lv Rw Ev Ew.
  destruct v' as [l|c|o ps|k e t]; destruct w' as [l'|c'|o' qs|k' e' t']; simpl in *;
    try (unfold read_at in E);
    repeat match goal with H : content ?c = None, E : context [content ?c] |- _ => rewrite H in E end;
    try discriminate;
    try (destruct Bv' as [_ [_ [_ K]]]; lia); try (destruct Bw' as [_ [_ [_ K]]]; lia).
  - inversion E. replace l' with l by lia. constructor.
  - inversion E. subst. constructor. auto.
  - inversion E. subst o'. constructor.
    assert (Sp : forall p, In p ps -> tsize (quote d p) <= n).
    { intros p I. pose proof (tsize_part (quote d p) (map (quote d) ps) (in_map _ _ _ I)). lia. }
    clear Sz E. rename H1 into E. revert Bv' Bw'. generalize (slots o) as bs. intros bs Bv' Bw'.
    revert qs bs Bv' Bw' E. induction ps as [|p ps IHp]; intros qs bs Bv Bw E; destruct qs as [|q qs]; simpl in *;
      try discriminate; [constructor |].
    inversion E. destruct Bv as [[Pp Bp] Bps]. destruct Bw as [[Pq Bq] Bqs]. constructor.
    + destruct (hd 0 bs) as [|b] eqn:Hb.
      * apply IHn; try (apply Sp; left; reflexivity); try congruence; auto.
      * destruct p as [| | |k e t]; simpl in Pp; try discriminate.
        destruct q as [| | |k' e' t']; simpl in Pq; try discriminate. subst k k'.
        constructor. destruct (below_opened _ _ _ _ Bp). destruct (below_opened _ _ _ _ Bq).
        apply IHn; auto.
        -- rewrite quote_closure by auto. apply Sp. left. auto.
        -- rewrite !quote_closure by auto. auto.
    + apply (IHp (fun p I => Sp p (or_intror I)) qs (tl bs)); auto.
Qed.

(* Two values that read back to one term are alike: comparing part by
   part finds every pair one term stands for. *)
Theorem quote_alike d v w : bind v = 0 -> bind w = 0 -> below d v -> below d w ->
  quote d v = quote d w -> alike d v w.
Proof. intros. eapply quote_alike_n; eauto. Qed.


(* ------------------------------------------------------------ a cell made under a binder *)

(* Where a cell was made under a binder and filled with that binder's
   variable, a call reads the variable's old level: evaluating the body
   with the argument gives the variable, where rewriting the cell first
   gives the argument. Reading back in an identity environment agrees
   with rewriting (`quote_eval_identity`); under a call it does not.
   The prototype refuses valid programs so (`given`, and `alike` opening
   a body at a fresh level). *)
Theorem call_misses_cell c a : depth c = 1 -> content c = Some (Var 0) ->
  quote 0 (eval [a] (Hole c)) = Var 0 /\ quote 0 (eval [a] (rewrite 1 (Hole c))) = quote 0 a.
Proof.
  intros D E. simpl. unfold read_at. rewrite D, E. simpl. split; auto.
Qed.

(* ------------------------------------------------------------ a contextual cell *)

(* The variables at or past `n` given the terms of `a`; cells left as
   they are. *)
Fixpoint subst (n : nat) (a : list term) (t : term) : term :=
  match t with
  | Var i => if i <? n then Var i else shift 0 n (nth (i - n) a (Hole 0))
  | Hole c => Hole c
  | Node o ps => Node o (along (fun b p => subst (n + b) a p) ps (slots o))
  end.

Lemma inst_shift d s x : cells_within d x ->
  forall m n, inst d (m + n) s (shift m n x) = shift m n (inst d m s x).
Proof.
  induction x as [i|h|o ps IH] using term_ind'; intros C m n; simpl in *.
  - destruct (i <? m) eqn:E; simpl.
    + apply Nat.ltb_lt in E. rewrite (proj2 (Nat.ltb_lt i (m + n))) by lia.
      rewrite (proj2 (Nat.ltb_lt i m)) by lia. auto.
    + apply Nat.ltb_ge in E. replace (i + n <? m + n) with false by (symmetry; apply Nat.ltb_ge; lia).
      rewrite shift_past by lia. replace (i + n - (m + n)) with (i - m) by lia. f_equal.
  - unfold read_at. destruct (content h); auto. rewrite shift_past by lia. f_equal. lia.
  - f_equal. rewrite !along_along. apply along_ext_free. apply all_map in C.
    rewrite Forall_forall in *. intros p I b. replace (m + n + b) with (m + b + n) by lia. apply IH; auto.
Qed.

(* Putting terms in for variables, then a substitution: the substitution
   put into the terms first. *)
Lemma inst_subst d s a u : Forall (cells_within d) a ->
  forall n, scoped (n + length a) u -> inst d n s (subst n a u) = inst d n (map (inst d 0 s) a) u.
Proof.
  intros Ca. induction u as [i|h|o ps IH] using term_ind'; intros n S; simpl in *.
  - destruct (i <? n) eqn:E; simpl; [rewrite E; auto |]. apply Nat.ltb_ge in E.
    rewrite (nth_indep (map (inst d 0 s) a) (Hole 0) (inst d 0 s (Hole 0))) by (rewrite length_map; lia).
    rewrite map_nth.
    rewrite Forall_forall in Ca. pose proof (inst_shift d s (nth (i - n) a (Hole 0))) as H.
    specialize (H (Ca (nth (i - n) a (Hole 0)) ltac:(apply nth_In; lia)) 0 n). simpl in H. rewrite H. auto.
  - auto.
  - f_equal. rewrite along_along. eapply along_ext; [exact S |].
    rewrite Forall_forall in *. intros p I b Sp. apply IH; auto.
    replace (n + b + length a) with (n + length a + b) by lia. auto.
Qed.

Lemma scoped_subst a u : forall n m, Forall (scoped m) a -> scoped (n + length a) u -> scoped (n + m) (subst n a u).
Proof.
  induction u as [i|h|o ps IH] using term_ind'; intros n m Sa S; simpl in *; auto.
  - destruct (i <? n) eqn:E; simpl; [apply Nat.ltb_lt in E; lia |]. apply Nat.ltb_ge in E.
    rewrite Forall_forall in Sa. pose proof (scoped_shift (nth (i - n) a (Hole 0)) 0 m n) as H. simpl in H.
    replace (n + m) with (m + n) by lia. apply H. apply Sa. apply nth_In. lia.
  - rewrite along_along. eapply all_along_impl; [exact S |]. rewrite Forall_forall in *.
    intros p I b Sp. replace (n + m + b) with ((n + b) + m) by lia. apply IH; auto.
    + apply Forall_forall. auto.
    + replace (n + b + length a) with (n + length a + b) by lia. auto.
Qed.

(* A contextual cell: its content is a body over the variables open where
   it was made, and a mention gives it terms for those variables. Read
   through, the mention is the content with those terms put in. Then
   evaluating in any environment, a call's included, and reading through
   agree: the environment reaches the cell through the mention's terms.
   This is the remedy for `call_misses_cell`. *)
Theorem contextual_commutes d env a u :
  Forall (scoped (length env)) a -> Forall (cells_within d) a -> scoped (length a) u ->
  quote d (eval env (subst 0 a u)) = quote d (eval (map (eval env) a) u).
Proof.
  intros Sa Ca Su. rewrite quote_eval_env.
  - rewrite quote_eval_env by (rewrite length_map; auto).
    rewrite inst_subst by auto. f_equal. rewrite map_map. apply map_ext_in. intros x I.
    rewrite Forall_forall in Sa. rewrite quote_eval_env by auto. auto.
  - apply (scoped_subst a u 0 (length env)); auto.
Qed.

End Terms.

Arguments Var {outline} i.
Arguments Hole {outline} c.
Arguments Node {outline} o parts.
Arguments Free {outline} l.
Arguments Empty {outline} c.
Arguments VNode {outline} o parts.
Arguments Clo {outline} k env body.
Arguments along {X A} f xs bs.
Arguments scoped {outline} slots n t.
Arguments shift {outline} slots c k t.
Arguments eval {outline} slots env t.
Arguments quote {outline} slots depth content d v.
Arguments inst {outline} slots depth content d n s t.
Arguments read_at {outline} slots depth content d c.
Arguments ids {outline} d.
