(* What a kind of node gives the engine, and what the engine derives from it.

   A kind of node says, through its one function `map`, an outline (its
   kind and its data: the struct with its parts left out) and its parts in
   one order, each standing under some number of variables more than the
   node: `piece` under none, `under` under one, the item i of a `list`
   under i. Here that is `slots : outline -> list nat`, one number per
   part. The part a use computes on (`used`) is read only by `Least.v`.

   A hole is contextual: it is made with a scope, the variables open
   where it is made, and filled at most once with a body over that scope
   (`content`, `arity`). A mention of it carries one term for each
   variable of the scope. Reading it through is giving the body the
   values of those terms: the same operation as a call.

   From that alone the engine derives, for every kind:
   - `eval`: what a term comes to in an environment. A part under no
     variable is evaluated; a part under k is kept with the environment
     (`Clo`). No step is taken: a step is a question (`Unfold`).
   - `quote`: a value read back at a depth, filled holes read through. A
     closure is read back as its body with the environment read back put
     in for its variables (`inst`); `quote_closure` proves this is the
     prototype's "give the closure fresh variables, evaluate, read back".
   - `alike`: two values compared part by part, each closure opened at
     the depth, each filled hole read through.
   - `rewrite`: a term with each filled hole read through. It needs no
     depth: a hole's body mentions only its scope.

   Proved, for every signature:
   - `quote_eval_env`: reading back what a term comes to is the term with
     the environment, read back, put in for its variables, and each filled
     hole read through with the environment reaching it through its
     mention.
   - `quote_eval_identity`: in the identity environment it is the term
     with its filled holes read through (`rewrite`); with none filled,
     the term itself (`quote_eval_empty`).
   - `quote_eval_quote`: evaluating a value read back gives a value with
     the same read-back.
   - `eval_quote_not_identity`: and not the same value, wherever a kind
     binds and a kind has no part.
   - `quote_closure`: the read-back of a closure is the prototype's.
   - `alike_quote`, `quote_alike`: two values are alike exactly where
     they read back to one term.
   - `contextual_commutes`: reading a hole through and evaluating, in any
     environment, a call's included, agree.
   - `call_reaches_a_hole_through_its_mention`: a hole whose mention
     carries no term is the same under every call. The prototype's holes
     carry none and keep their fill in the levels of the scope they were
     made in, so a call cannot reach the variables in the fill: it refuses
     valid programs (confirmed by running it).

   What each rests on is stated where it is used: a value is read back
   where its variables are open (`below`); every mention carries as many
   terms as its hole's scope has variables (`fits`); a hole's body
   mentions only its scope and no filled hole (the engine reads through
   as it fills).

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

(* A term: a variable by index, a mention of a hole with a term for each
   variable of its scope, a node. *)
Inductive term : Type :=
  | Var (i : nat)
  | Hole (c : nat) (context : list term)
  | Node (o : outline) (parts : list term).

(* A value: a free variable by level, a hole read while empty with the
   values of its scope, a node whose parts are values, a body under k
   variables with the values around it. *)
Inductive value : Type :=
  | Free (l : nat)
  | Empty (c : nat) (context : list value)
  | VNode (o : outline) (parts : list value)
  | Clo (k : nat) (env : list value) (body : term).

(* How many variables each hole's scope has, and what fills it: a body
   over its scope. *)
Variable arity : nat -> nat.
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
Hypothesis hole_case : forall c a, Forall P a -> P (Hole c a).
Hypothesis node_case : forall o ps, Forall P ps -> P (Node o ps).
Fixpoint term_ind' (t : term) : P t :=
  let fix go (ps : list term) : Forall P ps :=
    match ps with [] => Forall_nil P | p :: rest => Forall_cons p (term_ind' p) (go rest) end in
  match t with
  | Var i => var_case i
  | Hole c a => hole_case c a (go a)
  | Node o ps => node_case o ps (go ps)
  end.
End TermInd.

Section ValueInd.
Variable P : value -> Prop.
Hypothesis free_case : forall l, P (Free l).
Hypothesis empty_case : forall c vs, Forall P vs -> P (Empty c vs).
Hypothesis node_case : forall o ps, Forall P ps -> P (VNode o ps).
Hypothesis clo_case : forall k env t, Forall P env -> P (Clo k env t).
Fixpoint value_ind' (v : value) : P v :=
  let fix go (vs : list value) : Forall P vs :=
    match vs with [] => Forall_nil P | w :: rest => Forall_cons w (value_ind' w) (go rest) end in
  match v with
  | Free l => free_case l
  | Empty c vs => empty_case c vs (go vs)
  | VNode o ps => node_case o ps (go ps)
  | Clo k env t => clo_case k env t (go env)
  end.
End ValueInd.

Lemma map_ext_forall {X A} (f g : X -> A) xs : Forall (fun x => f x = g x) xs -> map f xs = map g xs.
Proof. intros F. apply map_ext_in. rewrite Forall_forall in F. auto. Qed.

Lemma map_id_forall {X} (f : X -> X) xs : Forall (fun x => f x = x) xs -> map f xs = xs.
Proof. intros F. induction F; simpl; f_equal; auto. Qed.

Lemma along_id {X} xs bs : along (fun (_ : nat) (x : X) => x) xs bs = xs.
Proof. revert bs. induction xs; intros; simpl; f_equal; auto. Qed.

Lemma along_nil {X A} (f : nat -> X -> A) xs : along f xs [] = map (f 0) xs.
Proof. induction xs; simpl; f_equal; auto. Qed.

Lemma Forall_impl_in {X} (P Q : X -> Prop) xs : Forall P xs -> (forall x, In x xs -> P x -> Q x) -> Forall Q xs.
Proof. intros F H. rewrite Forall_forall in *. auto. Qed.

(* ------------------------------------------------------------ terms *)

(* The variables at or past `c` moved out by `k`. *)
Fixpoint shift (c k : nat) (t : term) : term :=
  match t with
  | Var i => if i <? c then Var i else Var (i + k)
  | Hole h a => Hole h (map (shift c k) a)
  | Node o ps => Node o (along (fun b p => shift (c + b) k p) ps (slots o))
  end.

(* The variables a term mentions are fewer than `n`. *)
Fixpoint scoped (n : nat) (t : term) : Prop :=
  match t with
  | Var i => i < n
  | Hole _ a => all (map (scoped n) a)
  | Node o ps => all (along (fun b p => scoped (n + b) p) ps (slots o))
  end.

(* Every mention carries a term for each variable of its hole's scope. *)
Fixpoint fits (t : term) : Prop :=
  match t with
  | Var _ => True
  | Hole h a => length a = arity h /\ all (map fits a)
  | Node o ps => all (map fits ps)
  end.

(* A term that mentions no filled hole. *)
Fixpoint unfilled (t : term) : Prop :=
  match t with
  | Var _ => True
  | Hole c a => content c = None /\ all (map unfilled a)
  | Node o ps => all (map unfilled ps)
  end.

(* The variables at or past `n` given the terms of `a`, the first for the
   variable `n`; holes left as they are. *)
Fixpoint subst (n : nat) (a : list term) (t : term) : term :=
  match t with
  | Var i => if i <? n then Var i else shift 0 n (nth (i - n) a (Hole 0 []))
  | Hole h b => Hole h (map (subst n a) b)
  | Node o ps => Node o (along (fun b p => subst (n + b) a p) ps (slots o))
  end.

(* The same, each filled hole read through: its body given the terms of
   its mention. *)
Fixpoint inst (n : nat) (s : list term) (t : term) : term :=
  match t with
  | Var i => if i <? n then Var i else shift 0 n (nth (i - n) s (Hole 0 []))
  | Hole h b =>
      match content h with
      | Some u => subst 0 (map (inst n s) b) u
      | None => Hole h (map (inst n s) b)
      end
  | Node o ps => Node o (along (fun b p => inst (n + b) s p) ps (slots o))
  end.

(* `rewrite` of the prototype: each filled hole read through. *)
Fixpoint rewrite (t : term) : term :=
  match t with
  | Var i => Var i
  | Hole h b =>
      match content h with
      | Some u => subst 0 (map rewrite b) u
      | None => Hole h (map rewrite b)
      end
  | Node o ps => Node o (map rewrite ps)
  end.

(* ------------------------------------------------------------ values *)

Fixpoint eval (env : list value) (t : term) : value :=
  match t with
  | Var i => nth i env (Empty 0 [])
  | Hole c a => Empty c (map (eval env) a)
  | Node o ps => VNode o (along (fun b p => match b with 0 => eval env p | S _ => Clo b env p end) ps (slots o))
  end.

Fixpoint quote (d : nat) (v : value) : term :=
  match v with
  | Free l => Var (d - S l)
  | Empty c vs =>
      match content c with
      | Some u => inst 0 (map (quote d) vs) u
      | None => Hole c (map (quote d) vs)
      end
  | VNode o ps => Node o (map (quote d) ps)
  | Clo k env t => inst k (map (quote d) env) t
  end.

(* How many variables a value stands under: a closure's, or none. *)
Definition bind (v : value) : nat := match v with Clo k _ _ => k | _ => 0 end.

(* A value whose variables are open at depth `d`, each closure standing
   where its kind puts a part under as many variables, each hole with the
   values of its whole scope. *)
Fixpoint below (d : nat) (v : value) : Prop :=
  match v with
  | Free l => l < d
  | Empty c vs => length vs = arity c /\ all (map (fun e => bind e = 0 /\ below d e) vs)
  | VNode o ps => all (along (fun b p => bind p = b /\ below d p) ps (slots o))
  | Clo k env t => all (map (fun e => bind e = 0 /\ below d e) env) /\ scoped (k + length env) t /\ fits t /\ 0 < k
  end.

(* The identity environment of a depth: each variable its own free
   variable, the innermost first. *)
Definition ids (d : nat) : list value := map (fun i => Free (d - S i)) (seq 0 d).
(* The variables opened above a depth `d`, `k` of them. *)
Definition frees (d k : nat) : list value := map (fun i => Free (d + k - S i)) (seq 0 k).

(* A hole holds a body over its scope that mentions no filled hole (the
   engine reads through as it fills). *)
Hypothesis content_wf : forall c u, content c = Some u -> scoped (arity c) u /\ unfilled u /\ fits u.

(* ------------------------------------------------------------ shifting *)

Lemma shift_zero c t : shift c 0 t = t.
Proof.
  revert c. induction t as [i|h a IH|o ps IH] using term_ind'; intros c; simpl.
  - destruct (i <? c); f_equal; lia.
  - f_equal. apply map_id_forall. eapply Forall_impl; [| exact IH]. auto.
  - f_equal. rewrite (along_ext_free _ (fun _ p => p)); [apply along_id |].
    eapply Forall_impl; [| exact IH]. simpl. auto.
Qed.

(* Moving out what was moved out past the cutoff. *)
Lemma shift_shift c x k b u : c <= x -> shift (c + b) k (shift b x u) = shift b (x + k) u.
Proof.
  intros cx. revert b. induction u as [i|h a IH|o ps IH] using term_ind'; intros b; simpl.
  - destruct (i <? b) eqn:E; simpl.
    + apply Nat.ltb_lt in E. replace (i <? c + b) with true by (symmetry; apply Nat.ltb_lt; lia). auto.
    + apply Nat.ltb_ge in E. replace (i + x <? c + b) with false by (symmetry; apply Nat.ltb_ge; lia). f_equal. lia.
  - f_equal. rewrite map_map. apply map_ext_forall. eapply Forall_impl; [| exact IH]. auto.
  - f_equal. rewrite along_along. apply along_ext_free.
    eapply Forall_impl; [| exact IH]. simpl. intros p H b'. rewrite <- Nat.add_assoc. apply H.
Qed.

Lemma shift_add k m u : shift 0 m (shift 0 k u) = shift 0 (k + m) u.
Proof. apply (shift_shift 0 k m 0 u). lia. Qed.

Lemma shift_past c x k u : c <= x -> shift c k (shift 0 x u) = shift 0 (x + k) u.
Proof. intros H. pose proof (shift_shift c x k 0 u H) as E. rewrite Nat.add_0_r in E. auto. Qed.

(* Moving out past a cutoff, then in front of it: either order. *)
Lemma shift_commute c j k x : forall b, shift (c + j + b) k (shift b j x) = shift b j (shift (c + b) k x).
Proof.
  induction x as [i|h a IH|o ps IH] using term_ind'; intros b; simpl.
  - destruct (i <? b) eqn:E; simpl.
    + apply Nat.ltb_lt in E. rewrite (proj2 (Nat.ltb_lt i (c + j + b))) by lia.
      rewrite (proj2 (Nat.ltb_lt i (c + b))) by lia. simpl. rewrite (proj2 (Nat.ltb_lt i b)) by lia. auto.
    + apply Nat.ltb_ge in E. destruct (i <? c + b) eqn:F; simpl.
      * apply Nat.ltb_lt in F. rewrite (proj2 (Nat.ltb_lt (i + j) (c + j + b))) by lia.
        rewrite (proj2 (Nat.ltb_ge i b)) by lia. auto.
      * apply Nat.ltb_ge in F. rewrite (proj2 (Nat.ltb_ge (i + j) (c + j + b))) by lia.
        rewrite (proj2 (Nat.ltb_ge (i + k) b)) by lia. f_equal. lia.
  - f_equal. rewrite !map_map. apply map_ext_forall. eapply Forall_impl; [| exact IH]. auto.
  - f_equal. rewrite !along_along. apply along_ext_free. eapply Forall_impl; [| exact IH].
    simpl. intros p H b'. specialize (H (b + b')). rewrite !Nat.add_assoc in *. auto.
Qed.

(* Moving out what a substitution made moves out what it put in. *)
Lemma shift_subst c k X u : forall j, shift (c + j) k (subst j X u) = subst j (map (shift c k) X) u.
Proof.
  induction u as [i|h a IH|o ps IH] using term_ind'; intros j; simpl.
  - destruct (i <? j) eqn:E; simpl.
    + apply Nat.ltb_lt in E. rewrite (proj2 (Nat.ltb_lt i (c + j))) by lia. auto.
    + pose proof (shift_commute c j k (nth (i - j) X (Hole 0 [])) 0) as H.
      rewrite !Nat.add_0_r in H. rewrite H.
      change (Hole 0 []) with (shift c k (@Hole 0 [])) at 2. rewrite map_nth. auto.
  - f_equal. rewrite !map_map. apply map_ext_forall. eapply Forall_impl; [| exact IH]. auto.
  - f_equal. rewrite along_along. apply along_ext_free. eapply Forall_impl; [| exact IH].
    simpl. intros p H b. rewrite <- Nat.add_assoc. apply H.
Qed.

(* ------------------------------------------------------------ reading back what was evaluated *)

Lemma nth_map_in {X A} (f : X -> A) l i x a : i < length l -> nth i (map f l) a = f (nth i l x).
Proof. intros H. rewrite (nth_indep _ a (f x)) by (rewrite length_map; auto). apply map_nth. Qed.

(* Over a body with no filled hole, reading through puts in what `subst`
   puts in. *)
Lemma inst_unfilled n s u : unfilled u -> inst n s u = subst n s u.
Proof.
  revert n. induction u as [i|h a IH|o ps IH] using term_ind'; intros n U; simpl in *; auto.
  - destruct U as [E U]. rewrite E. f_equal. apply all_map in U. apply map_ext_forall.
    rewrite Forall_forall in *. intros x I. apply IH; auto.
  - f_equal. apply all_map in U. apply along_ext_free. rewrite Forall_forall in *. intros p I b. apply IH; auto.
Qed.

Theorem quote_eval_env d env t :
  scoped (length env) t -> quote d (eval env t) = inst 0 (map (quote d) env) t.
Proof.
  revert env. induction t as [i|h a IH|o ps IH] using term_ind'; intros env S; simpl in *.
  - rewrite shift_zero, Nat.sub_0_r. symmetry. apply nth_map_in. auto.
  - apply all_map in S. rewrite map_map.
    assert (M : map (fun x => quote d (eval env x)) a = map (inst 0 (map (quote d) env)) a).
    { apply map_ext_in. rewrite Forall_forall in *. intros x I. apply IH; auto. }
    rewrite M. destruct (content h) eqn:E; auto.
    apply inst_unfilled. apply (content_wf h t E).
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

Lemma inst_identity d t : forall n, scoped (n + d) t -> inst n (map Var (seq 0 d)) t = rewrite t.
Proof.
  induction t as [i|h a IH|o ps IH] using term_ind'; intros n S; simpl in *.
  - destruct (i <? n) eqn:E; auto. apply Nat.ltb_ge in E.
    rewrite nth_vars by lia. simpl. replace (i - n <? 0) with false by auto. f_equal. lia.
  - apply all_map in S. assert (M : map (inst n (map Var (seq 0 d))) a = map rewrite a).
    { apply map_ext_in. rewrite Forall_forall in *. intros x I. apply IH; auto. }
    rewrite M. auto.
  - f_equal. rewrite (map_is_along rewrite ps (slots o)). eapply along_ext; [exact S |].
    eapply Forall_impl; [| exact IH]. simpl. intros p H b Sb. apply H.
    replace (n + b + d) with (n + d + b) by lia. auto.
Qed.

(* In the identity environment, reading back what a term comes to is the
   term with its filled holes read through. *)
Theorem quote_eval_identity d t : scoped d t -> quote d (eval (ids d) t) = rewrite t.
Proof.
  intros S. rewrite quote_eval_env by (rewrite length_ids; auto).
  rewrite map_quote_ids. apply inst_identity. auto.
Qed.

Lemma rewrite_unfilled t : unfilled t -> rewrite t = t.
Proof.
  induction t as [i|h a IH|o ps IH] using term_ind'; intros U; simpl in *; auto.
  - destruct U as [E U]. rewrite E. f_equal. apply all_map in U. apply map_id_forall.
    rewrite Forall_forall in *. auto.
  - f_equal. apply all_map in U. apply map_id_forall. rewrite Forall_forall in *. auto.
Qed.

Corollary quote_eval_empty d t : scoped d t -> unfilled t -> quote d (eval (ids d) t) = t.
Proof. intros S U. rewrite quote_eval_identity, rewrite_unfilled; auto. Qed.

(* ------------------------------------------------------------ deeper *)

(* Moving out the read-back of a substitution moves out what it puts in. *)
Lemma shift_inst k s t : forall m, shift m k (inst m s t) = inst m (map (shift 0 k) s) t.
Proof.
  induction t as [i|h a IH|o ps IH] using term_ind'; intros m; simpl in *.
  - destruct (i <? m) eqn:E; simpl.
    + rewrite E. auto.
    + rewrite (shift_past m m k) by lia.
      change (Hole 0 []) with (shift 0 k (@Hole 0 [])) at 2. rewrite map_nth, shift_add.
      f_equal. lia.
  - assert (M : map (shift m k) (map (inst m s) a) = map (inst m (map (shift 0 k) s)) a).
    { rewrite map_map. apply map_ext_forall. eapply Forall_impl; [| exact IH]. auto. }
    destruct (content h).
    + pose proof (shift_subst m k (map (inst m s) a) t 0) as H. rewrite Nat.add_0_r in H.
      rewrite H, M. auto.
    + simpl. rewrite M. auto.
  - f_equal. rewrite along_along. apply along_ext_free.
    rewrite Forall_forall in *. intros p I b. apply IH; auto.
Qed.

(* A value read back deeper is the term read back, moved out. *)
Theorem quote_deeper d k v : below d v -> quote (d + k) v = shift (bind v) k (quote d v).
Proof.
  revert d. induction v as [l|c vs IH|o ps IH|k' env t IH] using value_ind'; intros d B; simpl in *.
  - f_equal. lia.
  - destruct B as [L Bv]. apply all_map in Bv.
    assert (M : map (quote (d + k)) vs = map (shift 0 k) (map (quote d) vs)).
    { rewrite map_map. apply map_ext_in. rewrite Forall_forall in *. intros e I.
      destruct (Bv e I) as [E B']. rewrite IH, E by auto. auto. }
    rewrite M. destruct (content c).
    + rewrite shift_inst. auto.
    + auto.
  - f_equal. rewrite along_map. rewrite (map_is_along (quote (d + k)) ps (slots o)).
    eapply along_ext; [exact B |].
    eapply Forall_impl; [| exact IH]. simpl. intros p H b [E Bp]. rewrite H by auto. rewrite E. auto.
  - destruct B as [Be _]. rewrite shift_inst. f_equal.
    rewrite map_map. apply all_map in Be. apply map_ext_in. intros e I.
    rewrite Forall_forall in IH, Be. destruct (Be e I) as [E B']. rewrite IH by auto. rewrite E. auto.
Qed.

(* The variables of a closure, read back as the first, and what is
   around it moved out past them. *)
Lemma inst_opened k s t : forall n,
  inst n (map Var (seq 0 k) ++ map (shift 0 k) s) t = inst (n + k) s t.
Proof.
  induction t as [i|h a IH|o ps IH] using term_ind'; intros n; simpl.
  - destruct (i <? n) eqn:E.
    + apply Nat.ltb_lt in E. replace (i <? n + k) with true by (symmetry; apply Nat.ltb_lt; lia). auto.
    + apply Nat.ltb_ge in E. destruct (i <? n + k) eqn:F.
      * apply Nat.ltb_lt in F. rewrite app_nth1 by (rewrite length_map, length_seq; lia).
        rewrite nth_vars by lia. simpl. f_equal. lia.
      * apply Nat.ltb_ge in F. rewrite app_nth2 by (rewrite length_map, length_seq; lia).
        rewrite length_map, length_seq. change (Hole 0 []) with (shift 0 k (@Hole 0 [])) at 1.
        rewrite map_nth, shift_add. f_equal; [lia | f_equal; lia].
  - assert (M : map (inst n (map Var (seq 0 k) ++ map (shift 0 k) s)) a = map (inst (n + k) s) a).
    { apply map_ext_forall. eapply Forall_impl; [| exact IH]. auto. }
    rewrite M. auto.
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
  intros [Be [S _]]. rewrite quote_eval_env by (rewrite length_app, length_frees; auto).
  rewrite map_app, map_quote_frees. simpl.
  replace (map (quote (d + k)) env) with (map (shift 0 k) (map (quote d) env)).
  - rewrite inst_opened. auto.
  - rewrite map_map. apply all_map in Be. apply map_ext_in. intros e I.
    rewrite Forall_forall in Be. destruct (Be e I) as [E B']. rewrite quote_deeper by auto. rewrite E. auto.
Qed.

(* ------------------------------------------------------------ evaluating what was read back *)

Lemma scoped_shift t : forall c n k, scoped (c + n) t -> scoped (c + n + k) (shift c k t).
Proof.
  induction t as [i|h a IH|o ps IH] using term_ind'; intros c n k S; simpl in *.
  - destruct (i <? c) eqn:E; simpl; [apply Nat.ltb_lt in E |]; lia.
  - apply all_map in S. apply all_map. apply Forall_map. rewrite Forall_forall in *. auto.
  - rewrite along_along. eapply all_along_impl; [exact S |].
    rewrite Forall_forall in *. intros p I b Sp.
    replace (c + n + k + b) with ((c + b) + n + k) by lia. apply IH; auto.
    replace (c + b + n) with (c + n + b) by lia. auto.
Qed.

Lemma scoped_mono t : forall n m, n <= m -> scoped n t -> scoped m t.
Proof.
  induction t as [i|h a IH|o ps IH] using term_ind'; intros n m L S; simpl in *.
  - lia.
  - apply all_map in S. apply all_map. rewrite Forall_forall in *. intros x I. eapply IH; eauto.
  - eapply all_along_impl; [exact S |]. rewrite Forall_forall in *. intros p I b Sp.
    eapply IH; [auto | | exact Sp]. lia.
Qed.

Lemma scoped_subst a u : forall n m, Forall (scoped m) a -> scoped (n + length a) u -> scoped (n + m) (subst n a u).
Proof.
  induction u as [i|h b IH|o ps IH] using term_ind'; intros n m Sa S; simpl in *.
  - destruct (i <? n) eqn:E; simpl; [apply Nat.ltb_lt in E; lia |]. apply Nat.ltb_ge in E.
    rewrite Forall_forall in Sa. pose proof (scoped_shift (nth (i - n) a (Hole 0 [])) 0 m n) as H. simpl in H.
    replace (n + m) with (m + n) by lia. apply H. apply Sa. apply nth_In. lia.
  - apply all_map in S. apply all_map. apply Forall_map. rewrite Forall_forall in *. intros x I. apply IH; auto.
    apply Forall_forall. auto.
  - rewrite along_along. eapply all_along_impl; [exact S |]. rewrite Forall_forall in *.
    intros p I b Sp. replace (n + m + b) with ((n + b) + m) by lia. apply IH; auto.
    + apply Forall_forall. auto.
    + replace (n + b + length a) with (n + length a + b) by lia. auto.
Qed.

Lemma scoped_inst d s t : Forall (scoped d) s -> fits t -> forall n, scoped (d + n) (inst n s t).
Proof.
  intros Ss. induction t as [i|h a IH|o ps IH] using term_ind'; intros F n; simpl in *.
  - destruct (i <? n) eqn:E; simpl; [apply Nat.ltb_lt in E; lia |].
    destruct (nth_in_or_default (i - n) s (Hole 0 [])) as [I | ->].
    + rewrite Forall_forall in Ss. pose proof (scoped_shift _ 0 d n (Ss _ I)). simpl in H. auto.
    + simpl. auto.
  - destruct F as [L Fa]. apply all_map in Fa.
    assert (Sa : Forall (scoped (d + n)) (map (inst n s) a)).
    { apply Forall_map. rewrite Forall_forall in *. intros x I. apply IH; auto. }
    destruct (content h) eqn:E.
    + destruct (content_wf h t E) as [St _]. apply (scoped_subst _ t 0 (d + n)); auto.
      rewrite length_map, L. auto.
    + simpl. apply all_map. auto.
  - rewrite along_along. apply all_map in F. apply all_along_forall.
    rewrite Forall_forall in *. intros p I b. rewrite <- Nat.add_assoc. apply IH; auto.
Qed.

Lemma unfilled_shift u : forall c k, unfilled u -> unfilled (shift c k u).
Proof.
  induction u as [i|h a IH|o ps IH] using term_ind'; intros c k U; simpl in *.
  - destruct (i <? c); simpl; auto.
  - destruct U as [E U]. split; auto. apply all_map in U. apply all_map. apply Forall_map.
    rewrite Forall_forall in *. auto.
  - apply all_map in U. apply all_map. clear - IH U. generalize (slots o).
    induction ps as [|p ps IHp]; intros bs; simpl; auto. inversion IH; inversion U; subst. constructor; auto.
Qed.

Lemma unfilled_subst a u : Forall unfilled a -> unfilled u ->
  forall n, scoped (n + length a) u -> unfilled (subst n a u).
Proof.
  intros Ua. induction u as [i|h b IH|o ps IH] using term_ind'; intros U n S; simpl in *.
  - destruct (i <? n) eqn:E; simpl; auto. apply Nat.ltb_ge in E.
    apply unfilled_shift. rewrite Forall_forall in Ua. apply Ua. apply nth_In. lia.
  - destruct U as [E U]. split; auto. apply all_map in U, S. apply all_map. apply Forall_map.
    rewrite Forall_forall in *. auto.
  - apply all_map in U. apply all_map. eapply Forall_along; [exact S |].
    rewrite Forall_forall in *. intros p I b Sp. apply IH; auto.
    replace (n + b + length a) with (n + length a + b) by lia. auto.
Qed.

Lemma unfilled_inst s t : Forall unfilled s -> fits t ->
  forall n, scoped (n + length s) t -> unfilled (inst n s t).
Proof.
  intros Us. induction t as [i|h a IH|o ps IH] using term_ind'; intros F n S; simpl in *.
  - destruct (i <? n) eqn:E; simpl; auto. apply Nat.ltb_ge in E.
    apply unfilled_shift. rewrite Forall_forall in Us. apply Us. apply nth_In. lia.
  - destruct F as [L Fa]. apply all_map in Fa, S.
    assert (Ua : Forall unfilled (map (inst n s) a)).
    { apply Forall_map. rewrite Forall_forall in *. intros x I. apply IH; auto. }
    destruct (content h) eqn:E.
    + destruct (content_wf h t E) as [St [Ut _]]. apply unfilled_subst; auto.
      rewrite length_map, L. auto.
    + simpl. split; auto. apply all_map. auto.
  - apply all_map in F. apply all_map. eapply Forall_along; [exact S |].
    rewrite Forall_forall in *. intros p I b Sp. apply IH; auto.
    replace (n + b + length s) with (n + length s + b) by lia. auto.
Qed.

Lemma quote_fits d v : below d v ->
  unfilled (quote d v) /\ scoped (d + bind v) (quote d v).
Proof.
  revert d. induction v as [l|c vs IH|o ps IH|k env t IH] using value_ind'; intros d B; simpl in *.
  - split; auto. lia.
  - destruct B as [L Bv]. apply all_map in Bv.
    assert (Fv : Forall (fun e => unfilled (quote d e) /\ scoped d (quote d e)) vs).
    { rewrite Forall_forall in *. intros e I. destruct (Bv e I) as [E B']. destruct (IH e I d B') as [U S'].
      rewrite E, Nat.add_0_r in S'. auto. }
    assert (U : Forall unfilled (map (quote d) vs)).
    { apply Forall_map. eapply Forall_impl; [| exact Fv]. simpl. intros x [H1 H2]; auto. }
    assert (S : Forall (scoped d) (map (quote d) vs)).
    { apply Forall_map. eapply Forall_impl; [| exact Fv]. simpl. intros x [H1 H2]; auto. }
    rewrite Nat.add_0_r. destruct (content c) eqn:E.
    + destruct (content_wf c t E) as [St [Ut Ft]]. split.
      * apply unfilled_inst; auto. rewrite length_map, L. auto.
      * pose proof (scoped_inst d _ t S Ft 0) as H. rewrite Nat.add_0_r in H. exact H.
    + simpl. split; [split; [auto | apply all_map; auto] | apply all_map; auto].
  - split.
    + apply all_map. apply Forall_map. eapply all_along_map; [exact B |].
      eapply Forall_impl; [| exact IH]. simpl. intros p H b [_ Bp]. apply H. auto.
    + rewrite Nat.add_0_r. rewrite (map_is_along (quote d) ps (slots o)), along_along.
      eapply all_along_impl; [exact B |].
      eapply Forall_impl; [| exact IH]. simpl. intros p H b [E Bp]. rewrite <- E. apply H. auto.
  - destruct B as [Be [S [F _]]]. apply all_map in Be.
    assert (Fe : Forall (fun e => unfilled (quote d e) /\ scoped d (quote d e)) env).
    { rewrite Forall_forall in *. intros e I. destruct (Be e I) as [E B']. destruct (IH e I d B') as [U S'].
      rewrite E, Nat.add_0_r in S'. auto. }
    split.
    + apply unfilled_inst; auto.
      * apply Forall_map. eapply Forall_impl; [| exact Fe]. simpl. intros x [H1 H2]; auto.
      * rewrite length_map. auto.
    + apply scoped_inst; auto. apply Forall_map. eapply Forall_impl; [| exact Fe]. simpl. intros x [H1 H2]; auto.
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
   empty hole with its context alike, the same outline with parts alike,
   two closures alike once opened at the depth; a filled hole is read
   through first, its body given the values of its context. *)
Inductive alike : nat -> value -> value -> Prop :=
  | alike_free d l : alike d (Free l) (Free l)
  | alike_empty d c vs ws : content c = None -> alikes d vs ws -> alike d (Empty c vs) (Empty c ws)
  | alike_node d o ps qs : alikes d ps qs -> alike d (VNode o ps) (VNode o qs)
  | alike_closure d k e t e' t' :
      alike (d + k) (eval (frees d k ++ e) t) (eval (frees d k ++ e') t') -> alike d (Clo k e t) (Clo k e' t')
  | alike_left d c vs u w : content c = Some u -> alike d (eval vs u) w -> alike d (Empty c vs) w
  | alike_right d c vs u v : content c = Some u -> alike d v (eval vs u) -> alike d v (Empty c vs)
with alikes : nat -> list value -> list value -> Prop :=
  | alikes_nil d : alikes d [] []
  | alikes_cons d v w vs ws : alike d v w -> alikes d vs ws -> alikes d (v :: vs) (w :: ws).

Scheme alike_mut := Induction for alike Sort Prop with alikes_mut := Induction for alikes Sort Prop.

Lemma below_mono v : forall d d', d <= d' -> below d v -> below d' v.
Proof.
  induction v as [l|c vs IH|o ps IH|k env t IH] using value_ind'; intros d d' L B; simpl in *.
  - lia.
  - destruct B as [Ln Bv]. split; auto. apply all_map in Bv. apply all_map.
    rewrite Forall_forall in *. intros e I. destruct (Bv e I). split; eauto.
  - eapply all_along_impl; [exact B |]. rewrite Forall_forall in *. intros p I b [E Bp]. split; eauto.
  - destruct B as [Be R]. split; [| auto].
    apply all_map in Be. apply all_map. rewrite Forall_forall in *. intros e I. destruct (Be e I). split; eauto.
Qed.

Lemma below_eval d env t :
  Forall (fun e => bind e = 0 /\ below d e) env -> scoped (length env) t -> fits t ->
  bind (eval env t) = 0 /\ below d (eval env t).
Proof.
  intros Be. revert env Be. induction t as [i|h a IH|o ps IH] using term_ind'; intros env Be S F; simpl in *.
  - rewrite Forall_forall in Be. apply Be. apply nth_In. auto.
  - destruct F as [L Fa]. split; auto. split; [rewrite length_map; auto |].
    apply all_map in Fa, S. apply all_map. apply Forall_map. rewrite Forall_forall in IH, Fa, S.
    apply Forall_forall. intros x I. apply IH; auto.
  - split; auto. apply all_map in F. rewrite along_along.
    eapply all_along_impl; [exact S |]. rewrite Forall_forall in IH, F. apply Forall_forall. intros p I b Sp.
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

(* A filled hole read through: its body given the values of its context. *)
Lemma content_below d c vs u : content c = Some u -> below d (Empty c vs) ->
  bind (eval vs u) = 0 /\ below d (eval vs u).
Proof.
  intros E [L Bv]. destruct (content_wf c u E) as [S [_ F]].
  apply below_eval; auto.
  - apply all_map. auto.
  - rewrite L. auto.
Qed.

Lemma quote_force d c vs u : content c = Some u -> below d (Empty c vs) ->
  quote d (eval vs u) = quote d (Empty c vs).
Proof.
  intros E [L _]. destruct (content_wf c u E) as [S _]. simpl. rewrite E.
  apply quote_eval_env. rewrite L. auto.
Qed.

Lemma below_opened d k e t : below d (Clo k e t) ->
  bind (eval (frees d k ++ e) t) = 0 /\ below (d + k) (eval (frees d k ++ e) t).
Proof.
  intros [Be [S [F K]]]. apply below_eval; auto.
  - apply Forall_app. split; [apply frees_below |]. apply all_map in Be.
    eapply Forall_impl; [| exact Be]. simpl. intros x [Z B]. split; auto. eapply below_mono; [| exact B]. lia.
  - rewrite length_app, length_frees. auto.
Qed.

Lemma all_along_nil {X} (P : nat -> X -> Prop) xs : all (map (P 0) xs) -> all (along P xs []).
Proof. rewrite along_nil. auto. Qed.

(* Two values the comparison finds alike read back to one term. *)
Theorem alike_quote d v w : alike d v w -> below d v -> below d w -> quote d v = quote d w.
Proof.
  intros A. revert A.
  apply (alike_mut
    (fun d v w _ => below d v -> below d w -> quote d v = quote d w)
    (fun d vs ws _ => forall bs, all (along (fun b p => bind p = b /\ below d p) vs bs) ->
       all (along (fun b p => bind p = b /\ below d p) ws bs) -> map (quote d) vs = map (quote d) ws)).
  - intros d' l B1 B2. auto.
  - intros d' c vs ws Ec A IH B1 B2. simpl in *. rewrite Ec. f_equal.
    destruct B1 as [_ B1]. destruct B2 as [_ B2]. apply (IH []); apply all_along_nil; auto.
  - intros d' o ps qs A IH B1 B2. simpl in *. f_equal. eauto.
  - intros d' k e t e' t' A IH B1 B2.
    rewrite <- (quote_closure d' k e t), <- (quote_closure d' k e' t') by auto.
    apply IH; apply below_opened; auto.
  - intros d' c vs u w' Ec A IH B1 B2. rewrite <- (quote_force d' c vs u) by auto.
    destruct (content_below d' c vs u Ec B1). apply IH; auto.
  - intros d' c vs u v' Ec A IH B1 B2. rewrite <- (quote_force d' c vs u) by auto.
    destruct (content_below d' c vs u Ec B2). apply IH; auto.
  - intros d' bs B1 B2. auto.
  - intros d' v' w' vs ws A IH As IHs bs B1 B2. simpl in *.
    destruct B1 as [[_ Bv] Bvs]. destruct B2 as [[_ Bw] Bws]. f_equal; eauto.
Qed.

(* ------------------------------------------------------------ the converse *)

Fixpoint tsize (t : term) : nat :=
  match t with Var _ => 1 | Hole _ a => S (list_sum (map tsize a)) | Node _ ps => S (list_sum (map tsize ps)) end.

Lemma tsize_pos t : 1 <= tsize t.
Proof. destruct t; simpl; lia. Qed.

Lemma tsize_part p ps : In p ps -> tsize p <= list_sum (map tsize ps).
Proof.
  induction ps as [|q ps IH]; simpl; [tauto |]. intros [<- | I]; [lia |]. specialize (IH I). lia.
Qed.

(* A value that is not a filled hole. *)
Definition settled (v : value) : Prop := match v with Empty c _ => content c = None | _ => True end.

Lemma settle d x : bind x = 0 -> below d x -> exists x',
  bind x' = 0 /\ below d x' /\ quote d x' = quote d x /\ settled x' /\
  (forall y, alike d x' y -> alike d x y) /\ (forall y, alike d y x' -> alike d y x).
Proof.
  revert d. induction x as [l|c vs IH|o ps IH|k e t IH] using value_ind'; intros d Z B;
    try (exists (Free l); repeat split; auto; fail); try (exists (VNode o ps); repeat split; auto; fail);
    try (simpl in B; destruct B as [_ [_ [_ K]]]; simpl in Z; lia).
  destruct (content c) as [u|] eqn:E; [| exists (Empty c vs); split; [auto |]; split; [exact B |]; repeat split; auto].
  destruct (content_below d c vs u E B) as [Zu Bu]. pose proof (quote_force d c vs u E B) as Q.
  destruct (content_wf c u E) as [S [U F]].
  destruct u as [i|h a|o ps].
  - simpl in S. destruct B as [L Bv]. apply all_map in Bv.
    assert (I : In (nth i vs (Empty 0 [])) vs) by (apply nth_In; lia).
    rewrite Forall_forall in IH, Bv. destruct (Bv _ I) as [Zi Bi].
    destruct (IH _ I d Zi Bi) as [x' [Z' [B' [Q' [S' [Lx Rx]]]]]].
    exists x'. split; [auto |]. split; [auto |]. split; [rewrite Q', <- Q; auto |]. split; [auto |].
    split; intros y A; [eapply alike_left | eapply alike_right]; eauto.
  - exists (eval vs (Hole h a)). split; [auto |]. split; [auto |]. split; [auto |].
    split; [simpl in U |- *; tauto |].
    split; intros y A; [eapply alike_left | eapply alike_right]; eauto.
  - exists (eval vs (Node o ps)). split; [auto |]. split; [auto |]. split; [auto |].
    split; [simpl; auto |].
    split; intros y A; [eapply alike_left | eapply alike_right]; eauto.
Qed.

Lemma parts_alike n d (IHn : forall v w, tsize (quote d v) <= n -> bind v = 0 -> bind w = 0 ->
    below d v -> below d w -> quote d v = quote d w -> alike d v w) :
  (forall k v w, tsize (quote (d + k) v) <= n -> bind v = 0 -> bind w = 0 ->
    below (d + k) v -> below (d + k) w -> quote (d + k) v = quote (d + k) w -> alike (d + k) v w) ->
  forall ps qs bs, all (along (fun b p => bind p = b /\ below d p) ps bs) ->
  all (along (fun b p => bind p = b /\ below d p) qs bs) ->
  map (quote d) ps = map (quote d) qs -> (forall p, In p ps -> tsize (quote d p) <= n) -> alikes d ps qs.
Proof.
  intros IHk. induction ps as [|p ps IHp]; intros qs bs Bv Bw E Sp; destruct qs as [|q qs]; simpl in *;
    try discriminate; [constructor |].
  inversion E. destruct Bv as [[Pp Bp] Bps]. destruct Bw as [[Pq Bq] Bqs]. constructor.
  - destruct (hd 0 bs) as [|b] eqn:Hb.
    + apply IHn; try (apply Sp; left; reflexivity); try congruence; auto.
    + destruct p as [| | |k e t]; simpl in Pp; try discriminate.
      destruct q as [| | |k' e' t']; simpl in Pq; try discriminate. subst k k'.
      constructor. destruct (below_opened _ _ _ _ Bp). destruct (below_opened _ _ _ _ Bq).
      apply IHk; auto.
      * rewrite quote_closure by auto. apply Sp. left. auto.
      * rewrite !quote_closure by auto. auto.
  - apply (IHp qs (tl bs)); auto.
Qed.

Lemma quote_alike_n n : forall d v w, tsize (quote d v) <= n -> bind v = 0 -> bind w = 0 ->
  below d v -> below d w -> quote d v = quote d w -> alike d v w.
Proof.
  induction n as [|n IHn]; intros d v w Sz Zv Zw Bv Bw E.
  { pose proof (tsize_pos (quote d v)). lia. }
  destruct (settle d v Zv Bv) as [v' [Zv' [Bv' [Ev [Sv [Lv _]]]]]].
  destruct (settle d w Zw Bw) as [w' [Zw' [Bw' [Ew [Sw [_ Rw]]]]]].
  apply Lv, Rw. rewrite <- Ev in Sz. rewrite <- Ev, <- Ew in E. clear v w Zv Zw Bv Bw Lv Rw Ev Ew.
  assert (Parts : forall ps qs bs, all (along (fun b p => bind p = b /\ below d p) ps bs) ->
    all (along (fun b p => bind p = b /\ below d p) qs bs) ->
    map (quote d) ps = map (quote d) qs -> (forall p, In p ps -> tsize (quote d p) <= n) -> alikes d ps qs).
  { apply (parts_alike n d (IHn d)). intros k. apply IHn. }
  destruct v' as [l|c vs|o ps|k e t]; destruct w' as [l'|c' ws|o' qs|k' e' t']; simpl in *;
    repeat match goal with H : content ?c = None, E : context [content ?c] |- _ => rewrite H in E end;
    try discriminate;
    try (destruct Bv' as [_ [_ [_ K]]]; lia); try (destruct Bw' as [_ [_ [_ K]]]; lia).
  - inversion E. replace l' with l by lia. constructor.
  - inversion E. subst c'. constructor; auto. destruct Bv' as [_ Bv]. destruct Bw' as [_ Bw].
    apply (Parts vs ws []); try (apply all_along_nil; auto); auto.
    intros p I. pose proof (tsize_part (quote d p) (map (quote d) vs) (in_map _ _ _ I)). cbn in Sz. lia.
  - inversion E. subst o'. constructor. apply (Parts ps qs (slots o)); auto.
    intros p I. pose proof (tsize_part (quote d p) (map (quote d) ps) (in_map _ _ _ I)). lia.
Qed.

(* Two values that read back to one term are alike: comparing part by
   part finds every pair one term stands for. *)
Theorem quote_alike d v w : bind v = 0 -> bind w = 0 -> below d v -> below d w ->
  quote d v = quote d w -> alike d v w.
Proof. intros. eapply quote_alike_n; eauto. Qed.

(* ------------------------------------------------------------ calls reach a hole through its mention *)

(* Putting terms in for variables, then reading through: reading through
   the terms first. *)
Lemma inst_shift s x : forall m n, inst (m + n) s (shift m n x) = shift m n (inst m s x).
Proof.
  induction x as [i|h a IH|o ps IH] using term_ind'; intros m n; simpl in *.
  - destruct (i <? m) eqn:E; simpl.
    + apply Nat.ltb_lt in E. rewrite (proj2 (Nat.ltb_lt i (m + n))) by lia.
      rewrite (proj2 (Nat.ltb_lt i m)) by lia. auto.
    + apply Nat.ltb_ge in E. replace (i + n <? m + n) with false by (symmetry; apply Nat.ltb_ge; lia).
      rewrite shift_past by lia. replace (i + n - (m + n)) with (i - m) by lia. f_equal.
  - assert (M : map (inst (m + n) s) (map (shift m n) a) = map (shift m n) (map (inst m s) a)).
    { rewrite !map_map. apply map_ext_forall. eapply Forall_impl; [| exact IH]. auto. }
    rewrite M. destruct (content h).
    + pose proof (shift_subst m n (map (inst m s) a) t 0) as H. rewrite Nat.add_0_r in H. auto.
    + auto.
  - f_equal. rewrite !along_along. apply along_ext_free.
    rewrite Forall_forall in *. intros p I b. replace (m + n + b) with (m + b + n) by lia. apply IH; auto.
Qed.

Lemma inst_subst s a u : forall n, scoped (n + length a) u -> inst n s (subst n a u) = inst n (map (inst 0 s) a) u.
Proof.
  induction u as [i|h b IH|o ps IH] using term_ind'; intros n S; simpl in *.
  - destruct (i <? n) eqn:E; simpl; [rewrite E; auto |]. apply Nat.ltb_ge in E.
    rewrite (nth_indep (map (inst 0 s) a) (Hole 0 []) (inst 0 s (Hole 0 []))) by (rewrite length_map; lia).
    rewrite map_nth. pose proof (inst_shift s (nth (i - n) a (Hole 0 [])) 0 n) as H. simpl in H. auto.
  - apply all_map in S.
    assert (M : map (inst n s) (map (subst n a) b) = map (inst n (map (inst 0 s) a)) b).
    { rewrite map_map. apply map_ext_in. rewrite Forall_forall in *. intros x I. apply IH; auto. }
    rewrite M. auto.
  - f_equal. rewrite along_along. eapply along_ext; [exact S |].
    rewrite Forall_forall in *. intros p I b Sp. apply IH; auto.
    replace (n + b + length a) with (n + length a + b) by lia. auto.
Qed.

(* Reading a hole through and evaluating, in any environment, agree with
   evaluating its mention's terms there and giving the body their values.
   The environment reaches the hole through the mention. *)
Theorem contextual_commutes d env a u :
  Forall (scoped (length env)) a -> scoped (length a) u ->
  quote d (eval env (subst 0 a u)) = quote d (eval (map (eval env) a) u).
Proof.
  intros Sa Su. rewrite quote_eval_env.
  - rewrite quote_eval_env by (rewrite length_map; auto).
    rewrite inst_subst by auto. f_equal. rewrite map_map. apply map_ext_in. intros x I.
    rewrite Forall_forall in Sa. rewrite quote_eval_env by auto. auto.
  - apply (scoped_subst a u 0 (length env)); auto.
Qed.

(* A hole whose mention carries no term is the same under every call: no
   environment reaches it. The prototype's holes are such holes, their
   fill kept in the levels of the scope they were made in; so a call of a
   function whose body holds one cannot put its argument there, and
   valid programs are refused. *)
Theorem call_reaches_a_hole_through_its_mention d env1 env2 c :
  quote d (eval env1 (Hole c [])) = quote d (eval env2 (Hole c [])).
Proof. reflexivity. Qed.

End Terms.

Arguments Var {outline} i.
Arguments Hole {outline} c context.
Arguments Node {outline} o parts.
Arguments Free {outline} l.
Arguments Empty {outline} c context.
Arguments VNode {outline} o parts.
Arguments Clo {outline} k env body.
Arguments along {X A} f xs bs.
Arguments scoped {outline} slots n t.
Arguments shift {outline} slots c k t.
Arguments subst {outline} slots n a t.
Arguments eval {outline} slots env t.
Arguments quote {outline} slots content d v.
Arguments inst {outline} slots content n s t.
Arguments ids {outline} d.
Arguments rewrite {outline} slots content t.
Arguments unfilled {outline} content t.
