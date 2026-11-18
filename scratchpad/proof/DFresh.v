(* A kept answer taken again with fresh holes is what running again
   gives, for every renaming that meets the hypotheses below. The only
   renaming of places that meets them is the identity
   (`moved_is_identity`, DFreshInstance.v), so as stated a hole is renamed
   only through its block's key, never through its place.

   A rule holds a cell only by identity (Design.v, above `path_code`), so
   renaming the cells of a run renames its answer and its store and
   changes nothing else. This file proves it as a simulation over every
   verb, frames and trials included: a run from a state `s` is matched,
   step for step, by a run of the renamed program from the renamed state
   `rstate s`, which ends in the renamed state and gives the renamed
   outcome (`renamed_runs_alike`, `taken_again`, `asked_again`).

   What a renaming is, as parameters of the theorem:
   - `r` renames cell names, injectively; `moved` renames places,
     injectively, commutes with the two ways a place grows (a step on,
     `advance`, and a rule begun under it, `0 :: _`), and keeps the order
     choosing reads (`earlier`); `rform` renames the forms of questions,
     injectively, and a renamed form has the same declaration.
   - `rename r` is its action on values: `cells_of (rename r v)` is
     `map r (cells_of v)`, and `rename r` is injective. A binding is
     renamed by its values, and a key by its form and the bindings of its
     view (`rkey`, read back with `path_of_code`), so the keys open, the
     keys of kept checks, cycles and `kept_inside` all follow.
   - A hole made at a place is renamed to the hole made at the moved
     place under the renamed keys (`r_hole`). A name is made from its
     question's key and its step, so it is renamed alike only where the
     step stays (`steady`, `r_name`): every place below the asker. A
     program run at the asker's own depth makes no name there
     (`makes_no_name`); the rules it asks may.
   - A fact `Made n` is renamed to `Made (r n)`; an `Owned` fact is not
     renamed. Whether a fact is made inside the frame (`made_inside`, at
     the moved mark under the renamed keys), and whether it was made since
     a place (`made_since`), read the same of the renamed fact.
   - The joins, the final answers and the declarations commute with the
     renaming; what a question assumes mentions no cell it moves.
   - The rules hold cells only by identity:
     `renamed (rule q) (rule (rform q))`, where `renamed p p'` says `p'`
     is `p` with its values, facts, forms and puts renamed, each
     continuation taking the renamed answer (`answer`).

   For one asker that asks at step `h` and again at step `h + d`, `moved`
   adds `d` to the step at the asker's depth of every block path, and `r`
   renames the holes made there alike. Owned facts are told at the try's
   own mark (Design.v, `made_inside`), which that `moved` keeps only where
   the asker is below the try's body: there `r_inside` holds for every
   mark.

   Outcomes are related, not equal: an answer by its renaming, a wait by
   the renamed fact, a conflict by the renamed value and the moved place,
   its subject renamed as a fact (a tell) or as a form (a check)
   (`rstop`).

   Outside it: an answer taken again under an asker with other questions
   open. Two cases are the design's own. A question that meets a cycle
   through the asker answers by what the asker assumes: `q` asking `q0`
   answers `Ok 7` where `q0` is not open and `Refused asks_itself` where
   it is, and the design records no such read. A rule that tells its
   block's owned fact stands in that block and is a conflict in another.
   The rest is a limit of this proof: the outer questions open are mapped
   by the renaming of keys, not by any injective map. *)
From Stdlib Require Import List Arith Bool Lia.
From Proof Require Import Design DCore DKey.
Import ListNotations.

Lemma same_path_eq a b : same_path a b = true <-> a = b.
Proof.
  revert b; induction a as [|x a IH]; intros [|y b]; simpl; split; intros H; try discriminate; auto.
  - apply andb_prop in H as [E H]. apply Nat.eqb_eq in E. apply IH in H. subst. auto.
  - inversion H; subst. rewrite Nat.eqb_refl. simpl. apply IH. auto.
Qed.

Lemma path_code_of_path fuel n : n <= fuel -> path_code (path_of fuel n) = n.
Proof.
  revert n. induction fuel as [|fuel IH]; intros n F.
  - destruct n; [reflexivity | lia].
  - destruct n as [|m]; [reflexivity |]. cbn [path_of].
    destruct (Cantor.of_nat m) as [q c] eqn:E. cbn [path_code].
    pose proof (Cantor.cancel_to_of m) as C. rewrite E in C.
    pose proof (Cantor.to_nat_non_decreasing q c) as D.
    rewrite IH by lia. rewrite C. reflexivity.
Qed.

Lemma path_code_of n : path_code (path_of_code n) = n.
Proof. apply path_code_of_path. lia. Qed.

Lemma fact_of_code_fact f : fact_of_code (fact_code f) = f.
Proof.
  unfold fact_of_code. destruct f as [b n|n]; cbn [fact_code].
  - rewrite Nat.odd_even, Nat.div2_double, Cantor.cancel_of_to. reflexivity.
  - rewrite Nat.odd_succ, Nat.even_mul, Nat.div2_succ_double. reflexivity.
Qed.

Section Fresh.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Local Abbreviation run := (run improve final cells_of rule declare).
Local Abbreviation tried := (tried improve final cells_of rule declare).
Local Abbreviation labels := (labels improve final cells_of rule declare).
Local Abbreviation asked := (asked improve final cells_of rule declare).
Local Abbreviation rounds := (rounds improve final cells_of rule declare).
Local Abbreviation checked := (checked improve final cells_of rule declare).
Local Abbreviation wake := (wake improve final cells_of rule declare).

(* The action of a renaming of cell names on values, the renaming, its
   action on places and on the forms of questions. *)
Variable rename : (nat -> nat) -> nat -> nat.
Variable r : nat -> nat.
Variable moved : list nat -> list nat.
Variable rform : nat -> nat.

Hypothesis r_injective : forall a b, r a = r b -> a = b.
Hypothesis rename_injective : forall a b, rename r a = rename r b -> a = b.
Hypothesis rename_cells : forall v, cells_of (rename r v) = map r (cells_of v).
Hypothesis r_is_hole : forall n, is_hole (r n) = is_hole n.
Hypothesis rform_injective : forall a b, rform a = rform b -> a = b.
Hypothesis moved_injective : forall a b, moved a = moved b -> a = b.
Hypothesis moved_begin : forall x, moved (0 :: x) = 0 :: moved x.
Hypothesis moved_advance : forall x, moved (advance x) = advance (moved x).
(* Choosing reads the order of places, outermost first. *)
Hypothesis moved_earlier : forall a b, earlier (rev (moved a)) (rev (moved b)) = earlier (rev a) (rev b).

(* ------------------------------------------------- the renaming *)

Definition rcode (k : nat) : nat := if Nat.odd k then S (2 * r (Nat.div2 k)) else k.
Definition rfact (f : fact) : fact := match f with Owned b n => Owned b n | Made n => Made (r n) end.
Definition rresult (x : result) : result := match x with Ok v => Ok (rename r v) | Refused d => Refused d end.
(* An optional value as the readings give it (`code`). *)
Definition rcoded (x : nat) : nat := match x with 0 => 0 | S v => S (rename r v) end.
Definition rbinding (b : binding) : binding :=
  Binding (rename r (type_ b)) (option_map (rename r) (value b)) (option_map (rename r) (known b)).
(* A key holds its question's form and the whole binding of each variable
   of its view, so it is renamed by reading it back. *)
Definition rbinding_code (n : nat) : nat :=
  let (t, rest) := Cantor.of_nat n in let (v, k) := Cantor.of_nat rest in
  Cantor.to_nat (rename r t, Cantor.to_nat (rcoded v, rcoded k)).
Definition rkey (k : nat) : nat :=
  let (q, c) := Cantor.of_nat k in Cantor.to_nat (rform q, path_code (map rbinding_code (path_of_code c))).
Definition rquestion (q : question) : question :=
  match q with
  | AtLeast f v => AtLeast (rfact f) (rename r v)
  | Final f => Final (rfact f)
  | Ruled q us => Ruled (rform q) us
  | _ => q
  end.
Definition rput (p : put) : put :=
  match p with
  | Bind t => Bind (rename r t)
  | Define t v => Define (rename r t) (rename r v)
  | Refine l v => Refine l (rename r v)
  | Context c v => Context c (option_map (rename r) v)
  end.
(* The renamed answer of each question: a count is no value, a cell is
   renamed as a cell, an optional value as one. *)
Definition answer (q : question) (x : result) : result :=
  match x with
  | Refused d => Refused d
  | Ok v =>
      match q with
      | AtLeast _ _ | Depth => Ok v
      | ValueAt _ | KnownAt _ | InForce _ => Ok (rcoded v)
      | NewCell _ => Ok (r v)
      | Final _ | Ruled _ _ | TypeAt _ => Ok (rename r v)
      end
  end.

Definition rentry (e : nat * nat) : nat * nat := (rcode (fst e), rename r (snd e)).
Definition ropen (e : nat * option nat) : nat * option nat := (rkey (fst e), option_map (rename r) (snd e)).
Definition rforce (e : nat * option nat) : nat * option nat := (fst e, option_map (rename r) (snd e)).
Definition rpending (c : pending) : pending :=
  Pending (rform (of_question c)) (rename r (told_answer c)) (option_map rcode (on c)) (map rbinding (at_scope c))
          (map rforce (at_forces c)) (map ropen (at_open c)) (of_uses c) (moved (at_place c)).
Definition rstate (s : state) : state :=
  State (map rentry (facts s)) (moved (place s)) (map rbinding (scope s)) (map rforce (forces s)) (map ropen (open s))
        (map rpending (waiting s)) (moved (mark s)).

Inductive renamed : prog -> prog -> Prop :=
  | renamed_ret x : renamed (Ret x) (Ret (rresult x))
  | renamed_ask q k k' : (forall x, renamed (k x) (k' (answer q x))) -> renamed (Ask q k) (Ask (rquestion q) k')
  | renamed_tell f v k k' : renamed k k' -> renamed (Tell f v k) (Tell (rfact f) (rename r v) k')
  | renamed_check q us a k k' : renamed k k' -> renamed (Check q us a k) (Check (rform q) us (rename r a) k')
  | renamed_put p b b' k k' : renamed b b' -> (forall x, renamed (k x) (k' (rresult x))) ->
      renamed (Put p b k) (Put (rput p) b' k')
  | renamed_attempt b b' k k' : renamed b b' -> (forall x, renamed (k x) (k' (rresult x))) ->
      renamed (Attempt b k) (Attempt b' k').

(* A program that makes no name at its own depth: its steps, not those
   of the rules it asks. *)
Inductive makes_no_name : prog -> Prop :=
  | no_name_ret x : makes_no_name (Ret x)
  | no_name_ask q k : q <> NewCell Name -> (forall x, makes_no_name (k x)) -> makes_no_name (Ask q k)
  | no_name_tell f v k : makes_no_name k -> makes_no_name (Tell f v k)
  | no_name_check q us a k : makes_no_name k -> makes_no_name (Check q us a k)
  | no_name_put p b k : makes_no_name b -> (forall x, makes_no_name (k x)) -> makes_no_name (Put p b k)
  | no_name_attempt b k : makes_no_name b -> (forall x, makes_no_name (k x)) -> makes_no_name (Attempt b k).

Inductive rstop : stop -> stop -> Prop :=
  | rstop_waits f : rstop (Waits f) (Waits (rcode f))
  | rstop_bounded : rstop Bounded Bounded
  | rstop_told a b p : rstop (Conflict a b p) (Conflict (rcode a) (rename r b) (moved p))
  | rstop_checked a b p : rstop (Conflict a b p) (Conflict (rform a) (rename r b) (moved p)).

Definition rout (f : result -> result) (o o' : outcome) : Prop :=
  match o with Gives x => o' = Gives (f x) | Stops t => exists t', o' = Stops t' /\ rstop t t' end.

(* A place whose step the renaming keeps: every place below the asker. *)
Definition steady (x : list nat) : Prop := here (moved x) = here x.

(* The renaming is one of what made each cell, and of what a frame and a
   check read of it. A name is made from its question's key and its step,
   so it follows the renaming where the step stays. *)
Hypothesis r_hole : forall keys x, r (cell_name Hole keys x) = cell_name Hole (map rkey keys) (moved x).
Hypothesis r_name : forall keys x, steady x -> r (cell_name Name keys x) = cell_name Name (map rkey keys) (moved x).
Hypothesis r_inside : forall o m f,
  made_inside (State [] [] [] [] (map ropen o) [] (moved m)) (rfact f) = made_inside (State [] [] [] [] o [] m) f.
Hypothesis r_since : forall x f, made_since (moved x) (rcode f) = made_since x f.
(* The joins, final answers and declarations commute with it. *)
Hypothesis improve_renamed : forall f a b,
  improve (rcode f) (rename r a) (rename r b) = option_map (rename r) (improve f a b).
Hypothesis final_renamed : forall f a, final (rcode f) (rename r a) = final f a.
Hypothesis declare_renamed : forall q, declare (rform q) = declare q.
Hypothesis join_renamed : forall q a b,
  join_of (declare q) (rename r a) (rename r b) = option_map (rename r) (join_of (declare q) a b).
Hypothesis passes_renamed : forall q a, passes (declare q) (rename r a) = passes (declare q) a.
Hypothesis assumed_fixed : forall q x, assumed (declare q) = Some x -> rename r x = x.
(* The rules hold cells only by identity. *)
Hypothesis rules_renamed : forall q, renamed (rule q) (rule (rform q)).

(* ------------------------------------------------- what commutes *)

Lemma odd_succ_double n : Nat.odd (S (2 * n)) = true.
Proof. rewrite Nat.odd_succ, Nat.even_mul. auto. Qed.

Lemma rcode_fact f : rcode (fact_code f) = fact_code (rfact f).
Proof.
  unfold rcode. destruct f as [b n|n]; cbn [fact_code rfact].
  - rewrite Nat.odd_even. auto.
  - rewrite odd_succ_double, Nat.div2_succ_double. auto.
Qed.

Lemma fact_of_rcode f : fact_of_code (rcode f) = rfact (fact_of_code f).
Proof. rewrite <- (fact_of_code_code f) at 1. rewrite rcode_fact, fact_of_code_fact. reflexivity. Qed.

Lemma rcode_injective a b : rcode a = rcode b -> a = b.
Proof.
  unfold rcode. pose proof (Nat.div2_odd a) as Ea. pose proof (Nat.div2_odd b) as Eb.
  destruct (Nat.odd a) eqn:Oa, (Nat.odd b) eqn:Ob; cbv iota beta in *; intros E.
  - injection E as E. assert (r (Nat.div2 a) = r (Nat.div2 b)) as E' by lia. apply r_injective in E'. lia.
  - exfalso. rewrite <- E, odd_succ_double in Ob. discriminate.
  - exfalso. rewrite E, odd_succ_double in Oa. discriminate.
  - auto.
Qed.

Lemma rcoded_injective a b : rcoded a = rcoded b -> a = b.
Proof.
  destruct a, b; simpl; intros E; try discriminate; [reflexivity |].
  injection E as E. apply rename_injective in E. subst. reflexivity.
Qed.

Lemma rcoded_code o : rcoded (code o) = code (option_map (rename r) o).
Proof. destruct o; auto. Qed.

Lemma of_nat_injective a b : Cantor.of_nat a = Cantor.of_nat b -> a = b.
Proof. intros E. rewrite <- (Cantor.cancel_to_of a), <- (Cantor.cancel_to_of b), E. reflexivity. Qed.

Lemma rbinding_code_injective a b : rbinding_code a = rbinding_code b -> a = b.
Proof.
  unfold rbinding_code. destruct (Cantor.of_nat a) as [ta ra] eqn:A, (Cantor.of_nat b) as [tb rb] eqn:B.
  destruct (Cantor.of_nat ra) as [va ka] eqn:RA, (Cantor.of_nat rb) as [vb kb] eqn:RB. intros E.
  apply to_nat_injective in E as [T E]. apply to_nat_injective in E as [V K].
  apply rename_injective in T. apply rcoded_injective in V, K. subst.
  rewrite <- RB in RA. apply of_nat_injective in RA. subst. rewrite <- B in A. apply of_nat_injective in A. auto.
Qed.

Lemma rbinding_code_code b : rbinding_code (binding_code b) = binding_code (rbinding b).
Proof. unfold rbinding_code, binding_code. rewrite !Cantor.cancel_of_to. simpl. rewrite !rcoded_code. reflexivity. Qed.

Lemma rkey_injective a b : rkey a = rkey b -> a = b.
Proof.
  unfold rkey. destruct (Cantor.of_nat a) as [qa ca] eqn:A, (Cantor.of_nat b) as [qb cb] eqn:B. intros E.
  apply to_nat_injective in E as [Q P]. apply rform_injective in Q. apply path_code_injective in P.
  apply map_injective in P; [| apply rbinding_code_injective].
  apply (f_equal path_code) in P. rewrite !path_code_of in P. subst.
  rewrite <- B in A. apply of_nat_injective in A. auto.
Qed.

Lemma rkey_key q v : rkey (key_of q v) = key_of (rform q) (map rbinding v).
Proof.
  unfold rkey, key_of. rewrite Cantor.cancel_of_to, path_of_code_code, !map_map.
  f_equal. f_equal. f_equal. apply map_ext. apply rbinding_code_code.
Qed.

Lemma stage_rkey k : stage_of_key declare (rkey k) = stage_of_key declare k.
Proof.
  unfold stage_of_key, rkey. destruct (Cantor.of_nat k) as [q c]. rewrite Cantor.cancel_of_to. simpl.
  rewrite declare_renamed. reflexivity.
Qed.

Lemma eqb_injective (g : nat -> nat) : (forall a b, g a = g b -> a = b) -> forall a b, Nat.eqb (g a) (g b) = Nat.eqb a b.
Proof.
  intros I a b. destruct (Nat.eqb a b) eqn:E.
  - apply Nat.eqb_eq in E. subst. apply Nat.eqb_refl.
  - apply Nat.eqb_neq. intros H. apply I in H. apply Nat.eqb_neq in E. auto.
Qed.

Lemma eqb_rcode a b : Nat.eqb (rcode a) (rcode b) = Nat.eqb a b.
Proof. apply eqb_injective, rcode_injective. Qed.
Lemma eqb_rename a b : Nat.eqb (rename r a) (rename r b) = Nat.eqb a b.
Proof. apply eqb_injective, rename_injective. Qed.
Lemma eqb_rkey a b : Nat.eqb (rkey a) (rkey b) = Nat.eqb a b.
Proof. apply eqb_injective, rkey_injective. Qed.

Lemma eqb_code_option a b : Nat.eqb (code (option_map (rename r) a)) (code (option_map (rename r) b)) = Nat.eqb (code a) (code b).
Proof. destruct a, b; simpl; auto. apply eqb_rename. Qed.

Lemma eqb_code_rcode a b : Nat.eqb (code (option_map rcode a)) (code (option_map rcode b)) = Nat.eqb (code a) (code b).
Proof. destruct a, b; simpl; auto. apply eqb_rcode. Qed.

Lemma same_path_moved a b : same_path (moved a) (moved b) = same_path a b.
Proof.
  destruct (same_path a b) eqn:E.
  - apply same_path_eq in E. subst. apply same_path_eq. auto.
  - destruct (same_path (moved a) (moved b)) eqn:F; auto. apply same_path_eq in F. apply moved_injective in F.
    subst. rewrite <- E. symmetry. apply same_path_eq. auto.
Qed.

Lemma find_facts l k : find (map rentry l) (rcode k) = option_map (rename r) (find l k).
Proof.
  induction l as [|[k' v] l IH]; simpl; auto. unfold rentry; simpl. rewrite eqb_rcode. destruct (Nat.eqb k k'); auto.
Qed.

Lemma find_open o k : find (map ropen o) (rkey k) = option_map (option_map (rename r)) (find o k).
Proof. induction o as [|[k' a] o IH]; simpl; auto. unfold ropen; simpl. rewrite eqb_rkey. destruct (Nat.eqb k k'); auto. Qed.

Lemma find_forces o k : find (map rforce o) k = option_map (option_map (rename r)) (find o k).
Proof. induction o as [|[k' a] o IH]; simpl; auto. destruct (Nat.eqb k k'); auto. Qed.

Lemma maker_renamed s : maker (rstate s) = map rkey (maker s).
Proof. unfold maker. simpl. rewrite !map_map. reflexivity. Qed.

Lemma view_renamed sc us : view_of (map rbinding sc) us = option_map (map rbinding) (view_of sc us).
Proof.
  induction us as [|l us IH]; simpl; auto. rewrite nth_error_map, IH.
  destruct (nth_error sc l), (view_of sc us); auto.
Qed.

Lemma made_inside_renamed s f : made_inside (rstate s) (rfact f) = made_inside s f.
Proof.
  transitivity (made_inside (State [] [] [] [] (map ropen (open s)) [] (moved (mark s))) (rfact f)); [reflexivity |].
  rewrite r_inside. reflexivity.
Qed.

Lemma holds_no_hole_renamed f v : holds_no_hole cells_of (rfact f) (rename r v) = holds_no_hole cells_of f v.
Proof.
  destruct f; simpl; auto. rewrite rename_cells. f_equal.
  induction (cells_of v) as [|c l IH]; simpl; auto. rewrite r_is_hole, IH. auto.
Qed.

Lemma told_renamed s f v :
  told improve cells_of (rstate s) (rfact f) (rename r v) = option_map rstate (told improve cells_of s f v).
Proof.
  unfold told. rewrite made_inside_renamed, holds_no_hole_renamed.
  destruct (made_inside s f && holds_no_hole cells_of f v)%bool; auto.
  rewrite <- rcode_fact. unfold tell_fact. simpl. rewrite find_facts.
  destruct (find (facts s) (fact_code f)) as [w|]; simpl; auto.
  rewrite improve_renamed. destruct (improve (fact_code f) w v) as [u|]; simpl; auto.
  rewrite eqb_rename. destruct (Nat.eqb u w); auto.
Qed.

Lemma set_nth_map {A B} (g : A -> B) l n a : set_nth (map g l) n (g a) = map g (set_nth l n a).
Proof. revert n; induction l as [|x l IH]; intros [|n]; simpl; auto. rewrite IH. auto. Qed.

Lemma enter_renamed p s : enter (rput p) (rstate s) = option_map rstate (enter p s).
Proof.
  destruct p as [t|t v|l v|c v]; simpl.
  - unfold rstate, with_scope. simpl. rewrite map_app. reflexivity.
  - unfold rstate, with_scope. simpl. rewrite map_app. reflexivity.
  - rewrite nth_error_map. destruct (nth_error (scope s) l) as [[t d [k|]]|]; simpl; auto.
    unfold rstate, with_scope. simpl. f_equal. f_equal.
    apply (set_nth_map rbinding (scope s) l (Binding t d (Some v))).
  - reflexivity.
Qed.

Lemma same_check_renamed c c' : same_check (rpending c) (rpending c') = same_check c c'.
Proof. unfold same_check. simpl. apply same_path_moved. Qed.

Lemma remove_one_renamed c l : remove_one (rpending c) (map rpending l) = map rpending (remove_one c l).
Proof. induction l as [|x l IH]; simpl; auto. rewrite same_check_renamed. destruct (same_check x c); simpl; congruence. Qed.

Lemma still_kept_renamed s c : still_kept (rstate s) (rpending c) = still_kept s c.
Proof.
  unfold still_kept. simpl. induction (waiting s) as [|x l IH]; simpl; auto.
  rewrite same_check_renamed, eqb_code_rcode, IH. auto.
Qed.

Lemma woken_renamed s f : woken (rstate s) (rcode f) = map rpending (woken s f).
Proof.
  unfold woken. simpl. induction (waiting s) as [|x l IH]; simpl; auto.
  destruct (on x) as [g|]; simpl; rewrite IH; auto. rewrite eqb_rcode. destruct (Nat.eqb g f); auto.
Qed.

Lemma same_open_renamed a b : same_open (map ropen a) (map ropen b) = same_open a b.
Proof.
  revert b; induction a as [|[q x] a IH]; intros [|[q' y] b]; simpl; auto. rewrite eqb_rkey, eqb_code_option, IH. auto.
Qed.

Lemma inside_renamed q o c : inside (rkey q) (map ropen o) (rpending c) = inside q o c.
Proof.
  unfold inside. simpl. rewrite !length_map, skipn_map.
  destruct (skipn (length (at_open c) - S (length o)) (at_open c)) as [|[q' a] rest]; simpl; auto.
  rewrite eqb_rkey, same_open_renamed. auto.
Qed.

Lemma kept_inside_renamed x q o l :
  kept_inside (moved x) (rkey q) (map ropen o) (map rpending l) = option_map rcode (kept_inside x q o l).
Proof.
  induction l as [|c l IH]; simpl; auto. rewrite inside_renamed.
  destruct (on c) as [f|]; simpl; auto. rewrite r_since. destruct (inside q o c && negb (made_since x f))%bool; auto.
Qed.

Lemma waits_outside_renamed s l : waits_outside (rstate s) (map rpending l) = option_map rcode (waits_outside s l).
Proof.
  induction l as [|c l IH]; simpl; auto. destruct (on c) as [f|]; simpl; auto.
  rewrite fact_of_rcode, made_inside_renamed. destruct (made_inside s (fact_of_code f)); auto.
Qed.

Lemma first_wait_renamed l : first_wait (map rpending l) = option_map rcode (first_wait l).
Proof. induction l as [|c l IH]; simpl; auto. destruct (on c); simpl; auto. Qed.

Lemma before_renamed c c' : before declare (rpending c) (rpending c') = before declare c c'.
Proof. unfold before, item_stage. simpl. rewrite !declare_renamed, moved_earlier. reflexivity. Qed.

Lemma next_item_renamed l : next_item declare (map rpending l) = option_map rpending (next_item declare l).
Proof.
  induction l as [|c l IH]; simpl; auto. rewrite IH.
  destruct (on c); simpl; [destruct (next_item declare l); auto |].
  destruct (next_item declare l) as [c'|]; simpl; auto. rewrite before_renamed. destruct (before declare c' c); auto.
Qed.

Lemma blocked_renamed s : blocked declare (rstate s) = option_map rcode (blocked declare s).
Proof.
  unfold blocked. change (waiting (rstate s)) with (map rpending (waiting s)).
  rewrite waits_outside_renamed. destruct (waits_outside s (waiting s)); auto.
  rewrite next_item_renamed. destruct (next_item declare (waiting s)); simpl; auto. apply first_wait_renamed.
Qed.

Lemma staged_renamed s : staged declare (rstate s) = staged declare s.
Proof. unfold staged. simpl. destruct (open s) as [|[k a] o]; simpl; auto. rewrite stage_rkey. auto. Qed.

Lemma committed_renamed s s1 : committed declare (rstate s) (rstate s1) = map rpending (committed declare s s1).
Proof.
  unfold committed. rewrite staged_renamed. destruct (staged declare s); auto. simpl.
  induction (waiting s) as [|c l IH]; simpl; auto. destruct (on c) as [f|]; simpl; [| auto].
  rewrite !find_facts, eqb_code_option.
  destruct (negb (Nat.eqb (code (find (facts s1) f)) (code (find (facts s) f)))); simpl; rewrite IH; auto.
Qed.

Lemma settled_renamed s1 o o' : rout rresult o o' -> rout rresult (settled s1 o) (settled (rstate s1) o').
Proof.
  unfold settled, settles. change (waiting (rstate s1)) with (map rpending (waiting s1)).
  destruct o as [[v|d]|t]; simpl; intros H.
  - subst. reflexivity.
  - subst. simpl. rewrite waits_outside_renamed.
    destruct (waits_outside s1 (waiting s1)); simpl; [eexists; split; [reflexivity | constructor] | reflexivity].
  - destruct H as [t' [E St]]. subst. inversion St; subst; simpl.
    + eexists; split; [reflexivity | constructor].
    + eexists; split; [reflexivity | constructor].
    + rewrite waits_outside_renamed. destruct (waits_outside s1 (waiting s1)); simpl;
        eexists; (split; [reflexivity | constructor]).
    + rewrite waits_outside_renamed. destruct (waits_outside s1 (waiting s1)); simpl;
        eexists; (split; [reflexivity | constructor]).
Qed.

Lemma agrees_renamed q a x : agrees declare (rform q) (rename r a) (rresult x) = agrees declare q a x.
Proof.
  unfold agrees. rewrite declare_renamed.
  destruct x as [b|d]; simpl; auto. rewrite join_renamed. destruct (join_of (declare q) b a); simpl; auto. apply eqb_rename.
Qed.

Lemma answer_ruled q us x : answer (Ruled q us) x = rresult x.
Proof. destruct x; auto. Qed.

Lemma asked_now_renamed q : asked_now declare (rquestion q) = asked_now declare q.
Proof. destruct q; simpl; auto. rewrite declare_renamed. auto. Qed.

Lemma assumed_map q : option_map (rename r) (assumed (declare q)) = assumed (declare (rform q)).
Proof.
  rewrite declare_renamed. destruct (assumed (declare q)) as [x|] eqn:E; simpl; auto. rewrite (assumed_fixed q x E). auto.
Qed.

(* The state operations a run takes. *)
Lemma rstate_with_place_advance s : rstate (with_place s (advance (place s))) = with_place (rstate s) (advance (place (rstate s))).
Proof. unfold rstate, with_place. simpl. rewrite moved_advance. auto. Qed.

Lemma rstate_closed s s1 : rstate (closed s s1) = closed (rstate s) (rstate s1).
Proof. unfold rstate, closed. simpl. rewrite moved_advance. auto. Qed.

Lemma rstate_undo s s1 : rstate (undo s s1) = undo (rstate s) (rstate s1).
Proof. unfold rstate, undo. simpl. rewrite !length_map, skipn_map. auto. Qed.

Lemma rstate_restore s s1 : rstate (restore s s1) = restore (rstate s) (rstate s1).
Proof. auto. Qed.

Lemma rstate_opened q a s :
  rstate (opened (key_of q (scope s)) a s) = opened (key_of (rform q) (scope (rstate s))) (option_map (rename r) a) (rstate s).
Proof.
  change (scope (rstate s)) with (map rbinding (scope s)). rewrite <- rkey_key.
  unfold rstate, opened. cbn -[rkey key_of]. rewrite moved_begin. reflexivity.
Qed.

Lemma rstate_viewed s v : rstate (viewed s v) = viewed (rstate s) (map rbinding v).
Proof. auto. Qed.

Lemma rstate_back s s1 : rstate (back s s1) = back (rstate s) (rstate s1).
Proof. auto. Qed.

Lemma rstate_framed s : rstate (framed s) = framed (rstate s).
Proof. unfold rstate, framed. simpl. rewrite moved_advance. auto. Qed.

Lemma rstate_rejoined s s1 : rstate (rejoined s s1) = rejoined (rstate s) (rstate s1).
Proof. auto. Qed.

Lemma rstate_rescope s c : rstate (rescope s c) = rescope (rstate s) (rpending c).
Proof. unfold rstate, rescope. simpl. rewrite remove_one_renamed. auto. Qed.

Lemma rstate_readied s c : rstate (readied s c) = readied (rstate s) (rpending c).
Proof. unfold rstate, readied. simpl. rewrite remove_one_renamed. auto. Qed.

Lemma rstate_keep s q a f us :
  rstate (keep (with_place s (advance (place s))) (Pending q a f (scope s) (forces s) (open s) us (place s))) =
  keep (with_place (rstate s) (advance (place (rstate s))))
       (Pending (rform q) (rename r a) (option_map rcode f) (scope (rstate s)) (forces (rstate s)) (open (rstate s)) us (place (rstate s))).
Proof. unfold rstate, keep, with_place. simpl. rewrite moved_advance. auto. Qed.

Lemma find_key s q v : find (open (rstate s)) (key_of (rform q) (map rbinding v)) = option_map (option_map (rename r)) (find (open s) (key_of q v)).
Proof. simpl. rewrite <- rkey_key. apply find_open. Qed.

Lemma kept_key s s1 q v :
  kept_inside (0 :: place (rstate s)) (key_of (rform q) (map rbinding v)) (open (rstate s)) (waiting (rstate s1)) =
  option_map rcode (kept_inside (0 :: place s) (key_of q v) (open s) (waiting s1)).
Proof. simpl. rewrite <- moved_begin, <- rkey_key. apply kept_inside_renamed. Qed.

(* ------------------------------------------------- steady places *)

Lemma here_advance x : here (advance x) = S (here x).
Proof. destruct x; auto. Qed.

Lemma steady_begin x : steady (0 :: x).
Proof. unfold steady. rewrite moved_begin. auto. Qed.

Lemma steady_advance x : steady x -> steady (advance x).
Proof. unfold steady. intros H. rewrite moved_advance, !here_advance, H. auto. Qed.

(* ------------------------------------------------- the readings *)

Ltac reading_done :=
  eexists; split; [reflexivity | split; [cbn; first [reflexivity | (eexists; split; [reflexivity | constructor])] | auto]].

Lemma reading_renamed s q o s1 :
  (q = NewCell Name -> steady (place s)) -> reading improve final s q = Some (o, s1) ->
  exists o', reading improve final (rstate s) (rquestion q) = Some (o', rstate s1) /\ rout (answer q) o o' /\
             (steady (place s) -> steady (place s1)).
Proof.
  intros Nn e. destruct q; simpl in e |- *; try discriminate; injection e as E1 E2; subst o s1.
  - rewrite <- rcode_fact, find_facts. destruct (find (facts s) (fact_code f)) as [w|]; simpl.
    + unfold at_least. rewrite improve_renamed. destruct (improve (fact_code f) v w) as [u|]; simpl.
      * rewrite eqb_rename. destruct (Nat.eqb u w); simpl; reading_done.
      * reading_done.
    + reading_done.
  - rewrite <- rcode_fact, find_facts. destruct (find (facts s) (fact_code f)) as [w|]; simpl.
    + rewrite final_renamed. destruct (final (fact_code f) w); simpl; reading_done.
    + reading_done.
  - eexists; split; [reflexivity | split; [cbn; rewrite length_map; reflexivity | auto]].
  - eexists; split; [reflexivity | split; [cbn | auto]].
    unfold entry. simpl. rewrite nth_error_map. destruct (nth_error (scope s) level); reflexivity.
  - eexists; split; [reflexivity | split; [cbn | auto]].
    unfold entry. simpl. rewrite nth_error_map. destruct (nth_error (scope s) level); simpl; [rewrite rcoded_code |]; reflexivity.
  - eexists; split; [reflexivity | split; [cbn | auto]].
    unfold entry. simpl. rewrite nth_error_map. destruct (nth_error (scope s) level); simpl; [rewrite rcoded_code |]; reflexivity.
  - eexists; split; [reflexivity | split; [cbn | auto]].
    rewrite find_forces. destruct (find (forces s) slot) as [o|]; simpl; [rewrite rcoded_code |]; reflexivity.
  - eexists; split; [| split; [cbn | apply steady_advance]].
    + rewrite rstate_with_place_advance. reflexivity.
    + rewrite maker_renamed. destruct kind.
      * rewrite r_hole. reflexivity.
      * rewrite r_name by auto. reflexivity.
Qed.

(* ------------------------------------------------- the simulation *)

Ltac here_next := first [solve [left; simpl; auto using steady_advance] | solve [right; match goal with N : makes_no_name _ |- _ => inversion N; subst; auto end]].

Theorem renamed_runs_alike :
  forall s p o s1, run s p o s1 -> (steady (place s) \/ makes_no_name p) -> forall p', renamed p p' ->
  exists o', run (rstate s) p' o' (rstate s1) /\ rout rresult o o' /\ (steady (place s) -> steady (place s1)).
Proof.
  apply (run_induction improve final cells_of rule declare
    (fun s p o s1 _ => (steady (place s) \/ makes_no_name p) -> forall p', renamed p p' ->
       exists o', run (rstate s) p' o' (rstate s1) /\ rout rresult o o' /\ (steady (place s) -> steady (place s1)))
    (fun s p o s1 _ => (steady (place s) \/ makes_no_name p) -> forall p', renamed p p' ->
       exists o', tried (rstate s) p' o' (rstate s1) /\ rout rresult o o' /\ (steady (place s) -> steady (place s1)))
    (fun s o s1 _ =>
       exists o', labels (rstate s) o' (rstate s1) /\ rout (fun x => x) o o' /\ (steady (place s) -> steady (place s1)))
    (fun s q o s1 _ => (q = NewCell Name -> steady (place s)) ->
       exists o', asked (rstate s) (rquestion q) o' (rstate s1) /\ rout (answer q) o o' /\ (steady (place s) -> steady (place s1)))
    (fun s q a o s1 _ =>
       exists o', rounds (rstate s) (rform q) (option_map (rename r) a) o' (rstate s1) /\ rout rresult o o' /\ steady (place s1))
    (fun s q us a o s1 _ =>
       exists o', checked (rstate s) (rform q) us (rename r a) o' (rstate s1) /\ rout (fun x => x) o o' /\
                  (steady (place s) -> steady (place s1)))
    (fun s cs o s1 _ =>
       exists o', wake (rstate s) (map rpending cs) o' (rstate s1) /\ rout (fun x => x) o o' /\
                  (steady (place s) -> steady (place s1)))).
  (* run *)
  - intros s x Hh p' Rn. inversion Rn; subst. exists (Gives (rresult x)). split; [constructor | split; [reflexivity | auto]].
  - intros s q k x s1 o s2 N _ IH1 _ IH2 Hh p' Rn. inversion Rn as [|q0 k0 k' Hk| | | |]; subst.
    assert (q = NewCell Name -> steady (place s)) as Nq
      by (intros E; subst; destruct Hh as [St|Nn]; [auto | inversion Nn; congruence]).
    destruct (IH1 Nq) as [o1 [A1 [O1 S1]]]. simpl in O1; subst o1.
    assert (steady (place s1) \/ makes_no_name (k x)) as H2 by (destruct Hh; here_next).
    destruct (IH2 H2 _ (Hk x)) as [o2 [A2 [O2 S2]]].
    exists o2. split; [eapply run_ask; [rewrite asked_now_renamed; auto | exact A1 | exact A2] | split; [auto | auto]].
  - intros s q k t0 s1 N _ IH Hh p' Rn. inversion Rn as [|q0 k0 k' Hk| | | |]; subst.
    assert (q = NewCell Name -> steady (place s)) as Nq
      by (intros E; subst; destruct Hh as [St|Nn]; [auto | inversion Nn; congruence]).
    destruct (IH Nq) as [o1 [A1 [[t' [E St']] S1]]]. subst o1.
    exists (Stops t'). split; [eapply run_ask_stops; [rewrite asked_now_renamed; auto | exact A1] | split; [eexists; split; eauto | auto]].
  - intros s q k o s1 N _ IH Hh p' Rn. inversion Rn as [|q0 k0 k' Hk| | | |]; subst.
    assert (steady (place (with_place s (advance (place s)))) \/ makes_no_name (k (Refused not_yet))) as H2
      by (destruct Hh; here_next).
    destruct (IH H2 _ (Hk (Refused not_yet))) as [o1 [A1 [O1 S1]]]. rewrite rstate_with_place_advance in A1.
    exists o1. split; [eapply run_ask_not_yet; [rewrite asked_now_renamed; auto | exact A1] |].
    split; [auto | intros St; apply S1; simpl; apply steady_advance; auto].
  - intros s f v k s1 s2 o s3 e _ IH1 _ IH2 Hh p' Rn. inversion Rn as [| |f0 v0 k0 k' Hk| | |]; subst.
    pose proof (told_renamed s f v) as T. rewrite e in T. simpl in T.
    destruct (tell_frame improve _ _ _ _ (told_tell improve cells_of _ _ _ _ e)) as [_ [_ P1]].
    destruct IH1 as [o1 [W [O1 S1]]]. simpl in O1; subst o1.
    assert (steady (place s2) \/ makes_no_name k) as H2 by (destruct Hh; [left; apply S1; rewrite P1; auto | here_next]).
    destruct (IH2 H2 _ Hk) as [o3 [A3 [O3 S3]]].
    exists o3. split; [eapply run_tell; [exact T | rewrite <- rcode_fact, woken_renamed; exact W | exact A3] |].
    split; [auto | intros St; apply S3, S1; rewrite P1; auto].
  - intros s f v k s1 t0 s2 e _ IH1 Hh p' Rn. inversion Rn as [| |f0 v0 k0 k' Hk| | |]; subst.
    pose proof (told_renamed s f v) as T. rewrite e in T. simpl in T.
    destruct (tell_frame improve _ _ _ _ (told_tell improve cells_of _ _ _ _ e)) as [_ [_ P1]].
    destruct IH1 as [o1 [W [[t' [E St']] S1]]]. subst o1.
    exists (Stops t'). split; [eapply run_tell_wake_stops; [exact T | rewrite <- rcode_fact, woken_renamed; exact W] |].
    split; [eexists; split; eauto | intros St; apply S1; rewrite P1; auto].
  - intros s f v k e Hh p' Rn. inversion Rn as [| |f0 v0 k0 k' Hk| | |]; subst.
    pose proof (told_renamed s f v) as T. rewrite e in T. simpl in T.
    exists (Stops (Conflict (fact_code (rfact f)) (rename r v) (place (rstate s)))).
    split; [apply run_tell_refused; exact T | split; [| auto]].
    eexists; split; [reflexivity |]. rewrite <- rcode_fact. apply rstop_told.
  - intros s q us a k s1 o s2 Z _ IH1 _ IH2 Hh p' Rn. inversion Rn as [| | |q0 us0 a0 k0 k' Hk| |]; subst.
    destruct IH1 as [o1 [C [O1 S1]]]. simpl in O1; subst o1.
    assert (steady (place s1) \/ makes_no_name k) as H2 by (destruct Hh; here_next).
    destruct (IH2 H2 _ Hk) as [o2 [A2 [O2 S2]]].
    exists o2. split; [eapply run_check; [rewrite declare_renamed; exact Z | exact C | exact A2] | split; [auto | auto]].
  - intros s q us a k t0 s1 Z _ IH Hh p' Rn. inversion Rn as [| | |q0 us0 a0 k0 k' Hk| |]; subst.
    destruct IH as [o1 [C [[t' [E St']] S1]]]. subst o1.
    exists (Stops t'). split; [eapply run_check_stops; [rewrite declare_renamed; exact Z | exact C] | split; [eexists; split; eauto | auto]].
  - intros s q us a k o s1 Z _ IH Hh p' Rn. inversion Rn as [| | |q0 us0 a0 k0 k' Hk| |]; subst.
    assert (steady (place (keep (with_place s (advance (place s))) (Pending q a None (scope s) (forces s) (open s) us (place s))))
            \/ makes_no_name k) as H2 by (destruct Hh; here_next).
    destruct (IH H2 _ Hk) as [o1 [A1 [O1 S1]]]. rewrite rstate_keep in A1.
    exists o1. split; [eapply run_check_later; [rewrite declare_renamed; exact Z | exact A1] |].
    split; [auto | intros St; apply S1; simpl; apply steady_advance; auto].
  - intros s p body k s0 x s1 o s2 e _ IH1 _ IH2 Hh p' Rn. inversion Rn as [| | | |p0 b b' k0 k' Hb Hk|]; subst.
    pose proof (enter_renamed p s) as En. rewrite e in En. simpl in En.
    destruct (enter_open p s s0 e) as [_ [_ [P0 _]]].
    assert (steady (place s0) \/ makes_no_name body) as H1 by (destruct Hh; [left; rewrite P0; auto | here_next]).
    destruct (IH1 H1 _ Hb) as [o1 [A1 [O1 S1]]]. simpl in O1; subst o1.
    assert (steady (place (restore s s1)) \/ makes_no_name (k x)) as H2
      by (destruct Hh; [left; simpl; apply S1; rewrite P0; auto | here_next]).
    destruct (IH2 H2 _ (Hk x)) as [o2 [A2 [O2 S2]]]. rewrite rstate_restore in A2.
    exists o2. split; [eapply run_put; [exact En | exact A1 | exact A2] |].
    split; [auto | intros St; apply S2; simpl; apply S1; rewrite P0; auto].
  - intros s p body k s0 t0 s1 e _ IH Hh p' Rn. inversion Rn as [| | | |p0 b b' k0 k' Hb Hk|]; subst.
    pose proof (enter_renamed p s) as En. rewrite e in En. simpl in En.
    destruct (enter_open p s s0 e) as [_ [_ [P0 _]]].
    assert (steady (place s0) \/ makes_no_name body) as H1 by (destruct Hh; [left; rewrite P0; auto | here_next]).
    destruct (IH H1 _ Hb) as [o1 [A1 [[t' [E St']] S1]]]. subst o1.
    exists (Stops t'). rewrite rstate_restore. split; [eapply run_put_stops; [exact En | exact A1] |].
    split; [eexists; split; eauto | intros St; simpl; apply S1; rewrite P0; auto].
  - intros s p body k o s2 e _ IH Hh p' Rn. inversion Rn as [| | | |p0 b b' k0 k' Hb Hk|]; subst.
    pose proof (enter_renamed p s) as En. rewrite e in En. simpl in En.
    assert (steady (place s) \/ makes_no_name (k (Refused put_refused))) as H2 by (destruct Hh; here_next).
    destruct (IH H2 _ (Hk (Refused put_refused))) as [o2 [A2 [O2 S2]]].
    exists o2. split; [eapply run_put_refused; [exact En | exact A2] | auto].
  - intros s body k v s1 s2 o s3 _ IH1 _ IH2 _ IH3 Hh p' Rn. inversion Rn as [| | | | |b b' k0 k' Hb Hk]; subst.
    assert (steady (place s) \/ makes_no_name body) as H1 by (destruct Hh; here_next).
    destruct (IH1 H1 _ Hb) as [o1 [T1 [O1 S1]]]. simpl in O1; subst o1.
    destruct IH2 as [o2 [W2 [O2 S2]]]. simpl in O2; subst o2.
    assert (steady (place s2) \/ makes_no_name (k (Ok v))) as H3 by (destruct Hh; [left; auto | here_next]).
    destruct (IH3 H3 _ (Hk (Ok v))) as [o3 [A3 [O3 S3]]].
    exists o3. split; [eapply run_attempt_ok; [exact T1 | rewrite committed_renamed; exact W2 | exact A3] | split; [auto | auto]].
  - intros s body k v s1 t0 s2 _ IH1 _ IH2 Hh p' Rn. inversion Rn as [| | | | |b b' k0 k' Hb Hk]; subst.
    assert (steady (place s) \/ makes_no_name body) as H1 by (destruct Hh; here_next).
    destruct (IH1 H1 _ Hb) as [o1 [T1 [O1 S1]]]. simpl in O1; subst o1.
    destruct IH2 as [o2 [W2 [[t' [E St']] S2]]]. subst o2.
    exists (Stops t'). split; [eapply run_attempt_wake_stops; [exact T1 | rewrite committed_renamed; exact W2] |].
    split; [eexists; split; eauto | auto].
  - intros s body k d s1 o s2 _ IH1 _ IH2 Hh p' Rn. inversion Rn as [| | | | |b b' k0 k' Hb Hk]; subst.
    assert (steady (place s) \/ makes_no_name body) as H1 by (destruct Hh; here_next).
    destruct (IH1 H1 _ Hb) as [o1 [T1 [O1 S1]]]. simpl in O1; subst o1.
    assert (steady (place (undo s s1)) \/ makes_no_name (k (Refused d))) as H2 by (destruct Hh; [left; simpl; auto | here_next]).
    destruct (IH2 H2 _ (Hk (Refused d))) as [o2 [A2 [O2 S2]]]. rewrite rstate_undo in A2.
    exists o2. split; [eapply run_attempt_refused; [exact T1 | exact A2] | split; [auto | intros St; apply S2; simpl; auto]].
  - intros s body k a b p s1 o s2 _ IH1 _ IH2 Hh p' Rn. inversion Rn as [| | | | |b0 b' k0 k' Hb Hk]; subst.
    assert (steady (place s) \/ makes_no_name body) as H1 by (destruct Hh; here_next).
    destruct (IH1 H1 _ Hb) as [o1 [T1 [[t' [E St']] S1]]]. subst o1.
    assert (exists a' b' p'', t' = Conflict a' b' p'') as [a' [b'' [p'' Ec]]] by (inversion St'; eauto). subst t'.
    assert (steady (place (undo s s1)) \/ makes_no_name (k (Refused conflicted))) as H2
      by (destruct Hh; [left; simpl; auto | here_next]).
    destruct (IH2 H2 _ (Hk (Refused conflicted))) as [o2 [A2 [O2 S2]]]. rewrite rstate_undo in A2.
    exists o2. split; [eapply run_attempt_conflict; [exact T1 | exact A2] | split; [auto | intros St; apply S2; simpl; auto]].
  - intros s body k t0 s1 _ IH Nc Hh p' Rn. inversion Rn as [| | | | |b b' k0 k' Hb Hk]; subst.
    assert (steady (place s) \/ makes_no_name body) as H1 by (destruct Hh; here_next).
    destruct (IH H1 _ Hb) as [o1 [T1 [[t' [E St']] S1]]]. subst o1.
    exists (Stops t'). rewrite rstate_undo. split; [eapply run_attempt_stops; [exact T1 |] |].
    + intros a b p Ec. subst t'. inversion St'; subst; eapply Nc; eauto.
    + split; [eexists; split; eauto | intros St; simpl; auto].
  (* tried *)
  - intros s body o s1 St _ IH Hh b' Rn. destruct (IH Hh _ Rn) as [o1 [A1 [O1 S1]]].
    exists (settled (rstate s1) o1). split; [apply tried_trial; [rewrite staged_renamed; auto | exact A1] |].
    split; [apply settled_renamed; auto | auto].
  - intros s body v s1 o s2 St _ IH1 _ IH2 Hh b' Rn.
    assert (steady (place (framed s)) \/ makes_no_name body) as H1 by (destruct Hh; [left; simpl; apply steady_advance; auto | right; auto]).
    destruct (IH1 H1 _ Rn) as [o1 [A1 [O1 S1]]]. simpl in O1; subst o1. rewrite rstate_framed in A1.
    destruct IH2 as [o2 [L2 [O2 S2]]].
    exists (settled (rstate s2) (match o2 with Gives _ => Gives (Ok (rename r v)) | Stops t => Stops t end)).
    rewrite rstate_rejoined. split; [eapply tried_frame; [rewrite staged_renamed; auto | exact A1 | exact L2] |].
    split; [apply settled_renamed | intros St'; apply S2, S1; simpl; apply steady_advance; auto].
    destruct o as [x|t]; [simpl in O2; subst o2; reflexivity |].
    destruct O2 as [t' [E St']]. subst o2. simpl. eexists; split; eauto.
  - intros s body o s1 St _ IH Nv Hh b' Rn.
    assert (steady (place (framed s)) \/ makes_no_name body) as H1 by (destruct Hh; [left; simpl; apply steady_advance; auto | right; auto]).
    destruct (IH H1 _ Rn) as [o1 [A1 [O1 S1]]]. rewrite rstate_framed in A1.
    exists (settled (rstate s1) o1). rewrite rstate_rejoined. split; [apply tried_frame_back; [rewrite staged_renamed; auto | exact A1 |] |].
    + intros w E. subst o1. destruct o as [[x|d]|t]; [exact (Nv x eq_refl) | simpl in O1; discriminate |].
      destruct O1 as [t' [E' _]]. discriminate.
    + split; [apply settled_renamed; auto | intros St'; simpl; apply S1; simpl; apply steady_advance; auto].
  (* labels *)
  - intros s E. exists (Gives (Ok 0)). split; [apply labels_done; simpl; rewrite E; reflexivity | split; [reflexivity | auto]].
  - intros s f B. exists (Stops (Waits (rcode f))).
    split; [apply labels_waits; rewrite blocked_renamed, B; reflexivity | split; [eexists; split; [reflexivity | constructor] | auto]].
  - intros s c s1 o s2 Wo Nx _ IH1 _ IH2.
    destruct IH1 as [o1 [C1 [O1 _]]]. simpl in O1; subst o1. rewrite rstate_rescope in C1.
    destruct IH2 as [o2 [L2 [O2 S2]]]. rewrite rstate_back in L2.
    exists o2. split; [eapply labels_next; [| | exact C1 | exact L2] | split; [auto | exact S2]].
    + change (waiting (rstate s)) with (map rpending (waiting s)). rewrite waits_outside_renamed, Wo. reflexivity.
    + change (waiting (rstate s)) with (map rpending (waiting s)). rewrite next_item_renamed, Nx. reflexivity.
  - intros s c t0 s1 Wo Nx _ IH.
    destruct IH as [o1 [C1 [[t' [E St']] _]]]. subst o1. rewrite rstate_rescope in C1.
    exists (Stops t'). rewrite rstate_back. split; [eapply labels_stops; [| | exact C1] | split; [eexists; split; eauto | auto]].
    + change (waiting (rstate s)) with (map rpending (waiting s)). rewrite waits_outside_renamed, Wo. reflexivity.
    + change (waiting (rstate s)) with (map rpending (waiting s)). rewrite next_item_renamed, Nx. reflexivity.
  (* asked *)
  - intros s q o s1 e Nq. destruct (reading_renamed s q o s1 Nq e) as [o' [E [O S]]].
    exists o'. split; [apply asked_here; exact E | auto].
  - intros s q us v x s1 Vs n Hr IH Ks Nq.
    destruct IH as [o1 [Rd [O1 S1]]]. simpl in O1; subst o1.
    rewrite rstate_viewed, assumed_map in Rd.
    assert (refused (rresult x) = refused x) as Rf by (destruct x; auto).
    exists (Gives (match rresult x with Ok w => if passes (declare (rform q)) w then Ok w else Refused not_passed | _ => rresult x end)).
    split; [| split].
    + replace (rstate (if refused x then undo s (closed s s1) else closed s s1))
        with (if refused (rresult x) then undo (rstate s) (closed (rstate s) (rstate s1)) else closed (rstate s) (rstate s1))
        by (rewrite Rf; destruct (refused x); [rewrite rstate_undo, rstate_closed | rewrite rstate_closed]; auto).
      eapply asked_ruled; [change (scope (rstate s)) with (map rbinding (scope s)); rewrite view_renamed, Vs; reflexivity
                          | rewrite find_key, n; reflexivity | exact Rd |].
      intros Rr. rewrite Rf in Rr. rewrite kept_key, (Ks Rr). reflexivity.
    + simpl. rewrite declare_renamed. destruct x as [w|d]; simpl; [rewrite passes_renamed; destruct (passes (declare q) w) |]; reflexivity.
    + intros St. destruct (refused x); simpl; apply steady_advance; auto.
  - intros s q us v d s1 c Vs n Hr IH Kc Nq.
    destruct IH as [o1 [Rd [O1 S1]]]. simpl in O1; subst o1.
    rewrite rstate_viewed, assumed_map in Rd.
    exists (Stops (Waits (rcode c))). rewrite rstate_undo, rstate_closed.
    split; [eapply asked_ruled_unsettled; [change (scope (rstate s)) with (map rbinding (scope s)); rewrite view_renamed, Vs; reflexivity
                                          | rewrite find_key, n; reflexivity | exact Rd | rewrite kept_key, Kc; reflexivity] |].
    split; [eexists; split; [reflexivity | constructor] | intros St; simpl; apply steady_advance; auto].
  - intros s q us v t0 s1 Vs n Hr IH Nq.
    destruct IH as [o1 [Rd [[t' [E St']] S1]]]. subst o1.
    rewrite rstate_viewed, assumed_map in Rd.
    exists (Stops t'). rewrite rstate_undo, rstate_closed.
    split; [eapply asked_ruled_stops; [change (scope (rstate s)) with (map rbinding (scope s)); rewrite view_renamed, Vs; reflexivity
                                      | rewrite find_key, n; reflexivity | exact Rd] |].
    split; [eexists; split; eauto | intros St; simpl; apply steady_advance; auto].
  - intros s q us v a Vs e Nq. exists (Gives (Ok (rename r a))). rewrite rstate_with_place_advance.
    split; [eapply asked_cycle; [change (scope (rstate s)) with (map rbinding (scope s)); rewrite view_renamed, Vs; reflexivity
                               | rewrite find_key, e; reflexivity] |].
    split; [reflexivity | intros St; simpl; apply steady_advance; auto].
  - intros s q us v Vs e Nq. exists (Gives (Refused asks_itself)). rewrite rstate_with_place_advance.
    split; [eapply asked_cycle_refused; [change (scope (rstate s)) with (map rbinding (scope s)); rewrite view_renamed, Vs; reflexivity
                                       | rewrite find_key, e; reflexivity] |].
    split; [reflexivity | intros St; simpl; apply steady_advance; auto].
  - intros s q us Vs Nq. exists (Gives (Refused no_entry)). rewrite rstate_with_place_advance.
    split; [apply asked_no_view; change (scope (rstate s)) with (map rbinding (scope s)); rewrite view_renamed, Vs; reflexivity |].
    split; [reflexivity | intros St; simpl; apply steady_advance; auto].
  (* rounds *)
  - intros s q a x s1 H IH M.
    destruct (IH (or_introl (steady_begin _)) _ (rules_renamed q)) as [o1 [A [O S]]]. simpl in O; subst o1.
    rewrite rstate_opened in A.
    exists (Gives (rresult x)). split; [apply rounds_found; [exact A |] | split; [reflexivity | apply S, steady_begin]].
    rewrite declare_renamed. destruct a as [y|], x as [w|d]; simpl in *; auto. rewrite join_renamed, M. reflexivity.
  - intros s q x v s1 y o s2 H IH J N Ks _ IH2.
    destruct (IH (or_introl (steady_begin _)) _ (rules_renamed q)) as [o1 [A [O S]]]. simpl in O; subst o1.
    rewrite rstate_opened in A.
    destruct IH2 as [o2 [A2 [O2 S2]]].
    exists o2. split; [| auto].
    eapply rounds_again; [exact A | rewrite declare_renamed, join_renamed, J; reflexivity
                         | intros E; apply rename_injective in E; auto | | exact A2].
    change (scope (rstate s)) with (map rbinding (scope s)). rewrite kept_key, Ks. reflexivity.
  - intros s q x v s1 y c H IH J N Kc.
    destruct (IH (or_introl (steady_begin _)) _ (rules_renamed q)) as [o1 [A [O S]]]. simpl in O; subst o1.
    rewrite rstate_opened in A.
    exists (Stops (Waits (rcode c))). split; [| split; [eexists; split; [reflexivity | constructor] | apply S, steady_begin]].
    eapply rounds_unsettled; [exact A | rewrite declare_renamed, join_renamed, J; reflexivity
                             | intros E; apply rename_injective in E; auto |].
    change (scope (rstate s)) with (map rbinding (scope s)). rewrite kept_key, Kc. reflexivity.
  - intros s q a t0 s1 H IH.
    destruct (IH (or_introl (steady_begin _)) _ (rules_renamed q)) as [o1 [A [[t' [E St']] S]]]. subst o1.
    rewrite rstate_opened in A.
    exists (Stops t'). split; [apply rounds_stops; exact A | split; [eexists; split; eauto | apply S, steady_begin]].
  (* checked *)
  - intros s q us a x s1 _ IH G. destruct (IH ltac:(intros E; discriminate E)) as [o1 [A [O S1]]]. simpl in O; subst o1.
    change (rquestion (Ruled q us)) with (Ruled (rform q) us) in A. rewrite answer_ruled in A.
    exists (Gives (Ok 0)). split; [eapply checked_now; [exact A | rewrite agrees_renamed; exact G] | split; [reflexivity | auto]].
  - intros s q us a x s1 _ IH G. destruct (IH ltac:(intros E; discriminate E)) as [o1 [A [O S1]]]. simpl in O; subst o1.
    change (rquestion (Ruled q us)) with (Ruled (rform q) us) in A. rewrite answer_ruled in A.
    exists (Stops (Conflict (rform q) (rename r a) (place (rstate s)))).
    split; [eapply checked_fails; [exact A | rewrite agrees_renamed; exact G] | split; [| auto]].
    eexists; split; [reflexivity | apply rstop_checked].
  - intros s q us a f s1 _ IH. destruct (IH ltac:(intros E; discriminate E)) as [o1 [A [[t' [E St]] S1]]]. subst o1.
    inversion St; subst.
    change (rquestion (Ruled q us)) with (Ruled (rform q) us) in A.
    exists (Gives (Ok 0)). rewrite rstate_keep.
    split; [eapply checked_kept; exact A | split; [reflexivity | intros St'; simpl; apply steady_advance; auto]].
  - intros s q us a t0 s1 _ IH Nw. destruct (IH ltac:(intros E; discriminate E)) as [o1 [A [[t' [E St]] S1]]]. subst o1.
    change (rquestion (Ruled q us)) with (Ruled (rform q) us) in A.
    exists (Stops t'). split; [apply checked_stops; [exact A |] | split; [eexists; split; eauto | auto]].
    intros g E. subst t'. inversion St; subst. eapply Nw; eauto.
  (* wake *)
  - intros s. exists (Gives (Ok 0)). split; [constructor | split; [reflexivity | auto]].
  - intros s c cs o s1 Ni _ IH. destruct IH as [o' [W [O S1]]]. exists o'. cbn [map].
    split; [apply wake_gone; [rewrite still_kept_renamed; auto | exact W] | auto].
  - intros s c cs o s1 I Z _ IH. destruct IH as [o' [W [O S1]]]. rewrite rstate_readied in W. exists o'. cbn [map].
    split; [apply wake_ready; [rewrite still_kept_renamed; auto | unfold item_stage; simpl; rewrite declare_renamed; exact Z | exact W] | auto].
  - intros s c cs s1 o s2 I Z _ IH1 _ IH2.
    destruct IH1 as [o1 [C [O _]]]. simpl in O; subst o1. rewrite rstate_rescope in C.
    destruct IH2 as [o2 [W [O2 S2]]]. rewrite rstate_back in W. exists o2. cbn [map].
    split; [eapply wake_some; [rewrite still_kept_renamed; auto | unfold item_stage; simpl; rewrite declare_renamed; exact Z | exact C | exact W] |].
    split; [auto | exact S2].
  - intros s c cs t0 s1 I Z _ IH.
    destruct IH as [o1 [C [[t' [E St]] _]]]. subst o1. rewrite rstate_rescope in C.
    exists (Stops t'). cbn [map]. rewrite rstate_back.
    split; [eapply wake_stops; [rewrite still_kept_renamed; auto | unfold item_stage; simpl; rewrite declare_renamed; exact Z | exact C] |].
    split; [eexists; split; eauto | auto].
Qed.

(* A program that makes no name at its own depth, run again where the
   cells its first run made are renamed, gives the renamed outcome and
   leaves the renamed store. *)
Theorem taken_again s p o s1 p' :
  run s p o s1 -> renamed p p' -> makes_no_name p -> exists o', run (rstate s) p' o' (rstate s1) /\ rout rresult o o'.
Proof.
  intros H Rn N. destruct (renamed_runs_alike _ _ _ _ H (or_intror N) _ Rn) as [o' [A [O _]]]. eauto.
Qed.

(* A question asked again gives the renamed answer and leaves the
   renamed store. *)
Theorem asked_again s q us o s1 :
  run s (Ask (Ruled q us) Ret) o s1 ->
  exists o', run (rstate s) (Ask (Ruled (rform q) us) Ret) o' (rstate s1) /\ rout rresult o o'.
Proof.
  intros H. apply (taken_again s _ o s1 _ H).
  - apply (renamed_ask (Ruled q us) Ret Ret). intros x. rewrite answer_ruled. constructor.
  - constructor; [discriminate | intros; constructor].
Qed.

End Fresh.
