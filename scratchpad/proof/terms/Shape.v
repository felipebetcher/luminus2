(* Equal by its shape is the same object: what a term must not contain,
   and what stays beside it.

   A cell or a name in a term is a number the run gave (an atom): another
   run, or another order of work in this one, gives the same thing another
   number. The key of a question numbers the atoms of its term in the
   order they first appear, as `Canonical.v` numbers variables, and the
   answer is translated back.

   - `canonical_renamed`: two terms equal up to a renumbering of their
     atoms have one canonical form, so one key finds both.
   - `canonical_translated_back`: the canonical form, with each number
     given back its atom, is the term.
   - `data_hides_it`: an atom kept as data of a kind, outside `map`, is
     not renumbered: the same block made in two runs has two keys, and the
     engine sees no atom there, so `rewrite`, `mentions` and the occurs
     check miss it. The prototype does so with `Instance.site`,
     `Reading.block`, `Defined.cell` and `Defined.root`. As a part, a leaf
     of the engine's, it is renumbered (`as_a_part_it_is_found`).
   - `kept_once_has_no_occurrence`: a store that keeps each shape once
     cannot keep a datum that differs between two occurrences of one
     shape (a place, a binder's name): the datum would split the shape in
     two objects.
   - `beside_loses_nothing`: a tree with a datum at each node is its term
     and a table from each node's path to its datum; the tree is rebuilt
     from the two. So a place or a name kept beside, by occurrence, loses
     nothing a diagnostic reads. The least kept beside is one datum per
     node of the written tree, none per object kept. Where it lives is
     `../boundary/Intake.v` (#1038): names in the written tree, places in
     force as contexts, read by a rule only when it refuses
     (`place_in_force`, `place_of_a_shared_part`, `names_leave_no_trace`).

   How far it holds: over every key and every store that keep a shape
   once; the atoms may be numbered by any naming that is distinct within
   a run (`../conduct/`, #1041, names a cell by its occurrence). *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Terms Canonical.
Import ListNotations.
Set Warnings "-register-all".

Section Shape.
Variable outline : Type.

Fixpoint atoms (t : term outline) : list nat :=
  match t with
  | Var _ => []
  | Hole c a => c :: flat_map atoms a
  | Node _ ps => flat_map atoms ps
  end.

Fixpoint ren (h : nat -> nat) (t : term outline) : term outline :=
  match t with
  | Var i => Var i
  | Hole c a => Hole (h c) (map (ren h) a)
  | Node o ps => Node o (map (ren h) ps)
  end.

Definition canonical (t : term outline) : term outline :=
  ren (fun c => index c (firsts (atoms t))) t.

Definition injective (g : nat -> nat) := forall x y, g x = g y -> x = y.

Lemma flat_map_ren g l : Forall (fun t => atoms (ren g t) = map g (atoms t)) l ->
  flat_map atoms (map (ren g) l) = map g (flat_map atoms l).
Proof. intros F. induction F; simpl; auto. rewrite map_app, H, IHF. auto. Qed.

Lemma atoms_ren g t : atoms (ren g t) = map g (atoms t).
Proof.
  induction t as [i|h a IH|o ps IH] using term_ind'; simpl; auto.
  - f_equal. apply flat_map_ren. auto.
  - apply flat_map_ren. auto.
Qed.

Lemma ren_ren h g t : ren h (ren g t) = ren (fun c => h (g c)) t.
Proof.
  induction t as [i|c a IH|o ps IH] using term_ind'; simpl; auto;
    f_equal; rewrite map_map; apply map_ext_in; rewrite Forall_forall in IH; auto.
Qed.

Lemma ren_ext_in h g t : (forall c, In c (atoms t) -> h c = g c) -> ren h t = ren g t.
Proof.
  induction t as [i|c a IH|o ps IH] using term_ind'; intros E; simpl in *; auto.
  - f_equal; [apply E; left; auto |]. apply map_ext_in. rewrite Forall_forall in IH. intros p I. apply IH; auto.
    intros c' A. apply E. right. apply in_flat_map. eauto.
  - f_equal. apply map_ext_in. rewrite Forall_forall in IH. intros p I. apply IH; auto.
    intros c A. apply E. apply in_flat_map. eauto.
Qed.

Lemma eqb_injective g x y : injective g -> Nat.eqb (g x) (g y) = Nat.eqb x y.
Proof.
  intros G. destruct (Nat.eqb x y) eqn:E.
  - apply Nat.eqb_eq in E. subst. apply Nat.eqb_refl.
  - apply Nat.eqb_neq. intros F. apply G in F. apply Nat.eqb_neq in E. auto.
Qed.

Lemma index_map g x l : injective g -> index (g x) (map g l) = index x l.
Proof.
  intros G. induction l as [|y l IH]; simpl; auto. rewrite eqb_injective by auto.
  destruct (Nat.eqb x y); auto.
Qed.

Lemma existsb_map g x l : injective g -> existsb (Nat.eqb (g x)) (map g l) = existsb (Nat.eqb x) l.
Proof. intros G. induction l; simpl; auto. rewrite eqb_injective, IHl by auto. auto. Qed.

Lemma firsts_from_map g seen l : injective g ->
  firsts_from (map g seen) (map g l) = map g (firsts_from seen l).
Proof.
  intros G. revert seen. induction l as [|x l IH]; intros seen; simpl; auto.
  rewrite existsb_map by auto. destruct (existsb (Nat.eqb x) seen); auto.
  replace (map g seen ++ [g x]) with (map g (seen ++ [x])) by (rewrite map_app; auto). auto.
Qed.

(* Two terms equal up to a renumbering of their atoms have one canonical
   form. *)
Theorem canonical_renamed g t : injective g -> canonical (ren g t) = canonical t.
Proof.
  intros G. unfold canonical. rewrite atoms_ren, ren_ren. unfold firsts.
  replace (@nil nat) with (map g []) by auto. rewrite firsts_from_map by auto.
  apply ren_ext_in. intros c _. apply index_map. auto.
Qed.

(* The canonical form, each number given back its atom, is the term. *)
Theorem canonical_translated_back t :
  ren (fun i => nth i (firsts (atoms t)) 0) (canonical t) = t.
Proof.
  unfold canonical. rewrite ren_ren. transitivity (ren (fun c => c) t).
  - apply ren_ext_in. intros c I. apply nth_error_nth. apply index_nth. apply firsts_from_has. auto.
  - clear. induction t as [i|c a IH|o ps IH] using term_ind'; simpl; auto; f_equal; apply map_id_forall; auto.
Qed.
End Shape.

(* ------------------------------------------------------------ an atom kept as data *)

(* A kind whose data holds the number the run gave a cell (the outline is
   that number). The same block made in two runs, numbered 5 and 7. *)
Theorem data_hides_it :
  atoms nat (Node 5 []) = [] /\
  (forall g, ren nat g (Node 5 []) <> Node 7 []) /\
  canonical nat (Node 5 []) <> canonical nat (Node 7 []).
Proof.
  repeat split; simpl; intros; discriminate.
Qed.

(* The same, the cell a part: a leaf of the engine's. *)
Theorem as_a_part_it_is_found :
  atoms nat (Node 0 [Hole 5 []]) = [5] /\ canonical nat (Node 0 [Hole 5 []]) = canonical nat (Node 0 [Hole 7 []]).
Proof. split; reflexivity. Qed.

(* ------------------------------------------------------------ what stays beside *)

Section Beside.
Variable outline A : Type.

(* A store keeps each shape once: what it keeps of a term is a function
   of the term. Two occurrences of one shape with two data: no such
   function gives both. *)
Theorem kept_once_has_no_occurrence (t : term outline) (a1 a2 : A) (datum : term outline -> A) :
  a1 <> a2 -> ~ (datum t = a1 /\ datum t = a2).
Proof. intros D [E1 E2]. congruence. Qed.

(* A written tree: a term with a datum at each node. *)
Inductive tree := Leaf (a : A) (t : term outline) | Branch (a : A) (o : outline) (kids : list tree).

Section TreeInd.
Variable P : tree -> Prop.
Hypothesis leaf_case : forall a t, P (Leaf a t).
Hypothesis branch_case : forall a o kids, Forall P kids -> P (Branch a o kids).
Fixpoint tree_ind' (x : tree) : P x :=
  match x with
  | Leaf a t => leaf_case a t
  | Branch a o kids => branch_case a o kids ((fix go (ks : list tree) : Forall P ks :=
       match ks with [] => Forall_nil P | k :: rest => Forall_cons k (tree_ind' k) (go rest) end) kids)
  end.
End TreeInd.

(* Leaves stand for what has no part: a variable or a cell. *)
Fixpoint strip (x : tree) : term outline :=
  match x with Leaf _ t => t | Branch _ o kids => Node o (map strip kids) end.

(* The datum at a path: the node reached by taking each part in turn. *)
Fixpoint at_path (x : tree) (p : list nat) (default : A) : A :=
  match p, x with
  | [], Leaf a _ => a
  | [], Branch a _ _ => a
  | i :: rest, Branch _ _ kids => at_path (nth i kids (Leaf default (Var 0))) rest default
  | _ :: _, Leaf _ _ => default
  end.

(* Each item with its place. *)
Fixpoint indexed {X B : Type} (f : nat -> X -> B) (xs : list X) (i : nat) : list B :=
  match xs with [] => [] | x :: rest => f i x :: indexed f rest (S i) end.

(* The tree rebuilt from a term and a table by path. *)
Fixpoint rebuild (t : term outline) (table : list nat -> A) : tree :=
  match t with
  | Node o ps => Branch (table []) o (indexed (fun i p => rebuild p (fun q => table (i :: q))) ps 0)
  | t => Leaf (table []) t
  end.

(* Leaves hold what has no part. *)
Fixpoint proper (x : tree) : Prop :=
  match x with
  | Leaf _ t => match t with Node _ _ => False | _ => True end
  | Branch _ _ kids => all (map proper kids)
  end.

Lemma rebuild_kids d (kids : list tree) : Forall (fun k => proper k -> forall T, (forall q, T q = at_path k q d) -> rebuild (strip k) T = k) kids ->
  all (map proper kids) ->
  forall ks n (T : list nat -> A), (forall j q, j < length ks -> T (n + j :: q) = at_path (nth j ks (Leaf d (Var 0))) q d) ->
  incl ks kids ->
  indexed (fun i p => rebuild p (fun q => T (i :: q))) (map strip ks) n = ks.
Proof.
  intros IH Pk. induction ks as [|k ks IHk]; intros n T E Inc; simpl; auto.
  rewrite Forall_forall in IH. apply all_map in Pk. rewrite Forall_forall in Pk. f_equal.
  - apply IH; [apply Inc; left; auto | apply Pk; apply Inc; left; auto |].
    intros q. specialize (E 0 q). rewrite Nat.add_0_r in E. apply E. simpl. lia.
  - apply IHk.
    + intros j q L. specialize (E (S j) q). replace (S n + j) with (n + S j) by lia. apply E. simpl. lia.
    + intros y I. apply Inc. right. auto.
Qed.

(* A tree with a datum at each node is rebuilt from its term and the
   table of its data by path. *)
Theorem beside_loses_nothing d x : proper x -> forall T, (forall q, T q = at_path x q d) -> rebuild (strip x) T = x.
Proof.
  induction x as [a t | a o kids IH] using tree_ind'; intros P T E; simpl in *.
  - destruct t; try contradiction; simpl; rewrite E; auto.
  - rewrite E. simpl. f_equal. apply (rebuild_kids d kids IH P kids 0 T).
    + intros j q L. rewrite E. auto.
    + intros y I. auto.
Qed.

Corollary beside_table d x : proper x -> rebuild (strip x) (fun q => at_path x q d) = x.
Proof. intros P. apply (beside_loses_nothing d); auto. Qed.
End Beside.
