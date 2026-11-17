(* Group 7 of the catalogue: choosing among rules.

   In the model a question has one rule, a tree the engine does not look
   inside. How several rules of features answer one question (the laws
   `One` and `Every`) is in Laws.v and in `scratchpad/proof/rules/`. What
   this group asks is what one rule can do with what it reads, and how
   answers join.

   - 7.1 `chain`: an ordered chain where a rule may decline: rule 1
     declines, rule 2 answers, rule 3 is never asked; with 2 and 3
     swapped the answer is rule 3's. Declining is an answer of its own
     (here 0), given before the rule tells anything; a rule that declines
     after it told something declines by a refusal that says so, which
     needs the refusal's reason (Refusals.v).
   - 7.2 `vetoes`: whether a definition unfolds reads every veto, each a
     fact: a lemma, a cycle not whole. Any one forbids.
   - 7.3 `chosen_by_data`: one rule chooses by the pair of kinds in its
     question and by a role told of a member.
   - 7.4 `stated_rules`: a rule of computation the program states is a
     fact; a step reads it, uses it where its left side matches, and
     not where it does not.
   - 7.5 `joins`: and(Stuck a, Different) is Different. "Otherwise the
     first Stuck" depends on the order its parts are joined in, so it is
     a fold in the rule's own order, never the join of a fact told by
     several rules; the least Stuck is free of order and would serve as
     such a join. Choosing a token by rank is free of order: two of one
     rank are ambiguous, a higher rank wins whatever the order. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Model.
From Catalogue Require Import Library.
Import ListNotations.

(* ------------------------------------------------------------- 7.1 *)

Definition consulted_3 := 900.

(* 0 declines; S v answers v. *)
Definition chained (q : nat) : prog :=
  match q with
  | 1 => give 0
  | 2 => give (S 20)
  | 3 => tell consulted_3 (told_once 1) (give (S 30))
  | _ => refuse
  end.

Fixpoint first_answer (rules : list nat) : prog :=
  match rules with
  | [] => refuse
  | r :: rest => ask (Ruled r) (fun a => match a with 0 => first_answer rest | S v => give v end)
  end.

Theorem chain :
  run by_law chained empty (first_answer [1; 2; 3]) (Ok 20) empty /\
  run by_law chained empty (first_answer [1; 3; 2]) (Ok 30) (State [(consulted_3, told_once 1)] 0 [] [] []).
Proof. split; runs. Qed.

(* ------------------------------------------------------------- 7.2 *)

Definition lemma_f := 910.
Definition whole_f := 911.
Definition unfolds_f := 1.

Definition vetoing (q : nat) : prog :=
  if Nat.eqb q unfolds_f then fact lemma_f (fun _ => give 0) (fact whole_f (fun _ => give 1) (give 0))
  else refuse.

Theorem vetoes :
  run by_law vetoing (State [(whole_f, 0); (lemma_f, 0)] 0 [] [] []) (Ask (Ruled unfolds_f) Ret) (Ok 0)
    (State [(whole_f, 0); (lemma_f, 0)] 0 [] [] []) /\
  run by_law vetoing empty (Ask (Ruled unfolds_f) Ret) (Ok 0) empty /\
  run by_law vetoing (State [(whole_f, 0)] 0 [] [] []) (Ask (Ruled unfolds_f) Ret) (Ok 1) (State [(whole_f, 0)] 0 [] [] []).
Proof. repeat split; runs. Qed.

(* ------------------------------------------------------------- 7.3 *)

Definition function_kind := 1.
Definition tuple_kind := 2.
Definition equal (a b : nat) := 10 * a + b.
Definition call_of_m := 50.
Definition role_m := 920.
Definition layout := 1.
Definition from_bits := 2.

Definition choosing (q : nat) : prog :=
  if Nat.eqb q call_of_m then fact role_m (fun r => give (if Nat.eqb r layout then 100 else 200)) refuse
  else if Nat.eqb q (equal function_kind function_kind) then give 1
  else if Nat.eqb q (equal tuple_kind tuple_kind) then give 2
  else refuse.

Theorem chosen_by_data :
  run by_law choosing empty (Ask (Ruled (equal function_kind function_kind)) Ret) (Ok 1) empty /\
  run by_law choosing empty (Ask (Ruled (equal tuple_kind tuple_kind)) Ret) (Ok 2) empty /\
  run by_law choosing (State [(role_m, layout)] 0 [] [] []) (Ask (Ruled call_of_m) Ret) (Ok 100) (State [(role_m, layout)] 0 [] [] []) /\
  run by_law choosing (State [(role_m, from_bits)] 0 [] [] []) (Ask (Ruled call_of_m) Ret) (Ok 200) (State [(role_m, from_bits)] 0 [] [] []).
Proof. repeat split; runs. Qed.

(* ------------------------------------------------------------- 7.4 *)

Definition rules_of_f := 930.     (* told: 1 for f(S(n)) = g(n) *)
Definition zero_ctor := 0.
Definition succ_ctor := 1.
Definition step_f (ctor n : nat) := 100 + 10 * ctor + n.
Definition g_of (n : nat) := 200 + n.

(* A step of f(c(n)): where a stated rule's left side is c, its right
   side; where none matches, f(c(n)) stays as it is (0). *)
Definition stepping (q : nat) : prog :=
  let ctor := (q - 100) / 10 in let n := (q - 100) mod 10 in
  fact rules_of_f (fun r => give (if andb (Nat.eqb r (told_once 1)) (Nat.eqb ctor succ_ctor) then g_of n else 0)) (give 0).

Theorem stated_rules :
  run by_law stepping empty (Ask (Ruled (step_f succ_ctor 2)) Ret) (Ok 0) empty /\
  run by_law stepping empty (tell rules_of_f (told_once 1) (Ask (Ruled (step_f succ_ctor 2)) Ret)) (Ok (g_of 2))
    (State [(rules_of_f, told_once 1)] 0 [] [] []) /\
  run by_law stepping (State [(rules_of_f, told_once 1)] 0 [] [] []) (Ask (Ruled (step_f zero_ctor 2)) Ret) (Ok 0)
    (State [(rules_of_f, told_once 1)] 0 [] [] []).
Proof. repeat split; runs. Qed.

(* ------------------------------------------------------------- 7.5 *)

Inductive conversion := Same | Different | Stuck (a : nat).

Definition and_first (x y : conversion) : conversion :=
  match x, y with
  | Different, _ | _, Different => Different
  | Stuck a, _ => Stuck a
  | Same, y => y
  end.

Definition and_least (x y : conversion) : conversion :=
  match x, y with
  | Different, _ | _, Different => Different
  | Stuck a, Stuck b => Stuck (Nat.min a b)
  | Stuck a, Same | Same, Stuck a => Stuck a
  | Same, Same => Same
  end.

Lemma and_least_comm x y : and_least x y = and_least y x.
Proof. destruct x, y; simpl; auto. rewrite Nat.min_comm. auto. Qed.

Lemma and_least_assoc x y z : and_least (and_least x y) z = and_least x (and_least y z).
Proof. destruct x, y, z; simpl; auto. rewrite Nat.min_assoc. auto. Qed.

(* A token chosen among candidates of ranks: the one of the highest rank,
   or none where two share it. *)
Definition best (l : list (nat * nat)) := fold_right (fun c m => Nat.max (fst c) m) 0 l.
Definition choose (l : list (nat * nat)) : option nat :=
  match filter (fun c => Nat.eqb (fst c) (best l)) l with [c] => Some (snd c) | _ => None end.

Theorem joins :
  and_first (Stuck 1) Different = Different /\
  and_first (Stuck 1) (Stuck 2) <> and_first (Stuck 2) (Stuck 1) /\
  (forall x y, and_least x y = and_least y x) /\
  (forall x y z, and_least (and_least x y) z = and_least x (and_least y z)) /\
  choose [(1, 10); (1, 11)] = None /\
  choose [(2, 10); (1, 11)] = Some 10 /\
  choose [(1, 11); (2, 10)] = Some 10.
Proof.
  repeat split; try reflexivity; try discriminate.
  - apply and_least_comm.
  - apply and_least_assoc.
Qed.
