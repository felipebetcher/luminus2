(* A refusal that carries a reason: the variant of the model that says
   4.3, 12.1 and 14.2.

   What a failed attempt or question lets out is its result alone: the
   state goes back to where it was, cells aside (`undo_restores`). In
   Model.v a failing result is `Wrong`, which carries nothing, or
   `Waits f`, which carries the fact it waits on. A probe's summary, a
   refusal's reason and place, an oracle's verdict must leave an extent
   that is taken back, so they must ride on the failing result. Riding
   on `Waits` makes them waits: `summary_rides_on_waits` (TakingBack.v)
   shows a check keeping such a probe on a fact that is never told.

   The variant: `Wrong (why : nat)`. `check.sh` makes it from Model.v and
   Bounds.v by five substitutions and nothing else (build/RefusalModel.v,
   build/RefusalBounds.v): the type of results, and the four places the
   engine refuses, each naming its reason (a level past the scope, a tell
   whose join refuses, a put refused, a question that asks itself). Every
   proof of the two files goes through unchanged, so `deterministic`,
   `extent`, `grows`, `undo_restores`, `budget_only_refuses` and the
   rest hold of the variant as they are: no proof of the model looks at
   a refusal but through `ok`. The engine does not read a reason; it
   passes it out of what it takes back. A reason is a number, so it
   holds nothing of the region it leaves.

   - 4.3 `probe`: each constructor is tried: ?u solved to it and the head
     read, then everything taken back, the head carried out on the
     refusal. ?u is solved to the one constructor that gives head h, and
     nothing of the trials remains.
   - 12.1 `refusal_is_data`: a comparison refuses with its place and both
     types; the driver reports them. The engine's own refusals name
     their reasons.
   - 14.2 `oracle_try`: a mutant is walked from the state where the
     original was first reached, and the state is given back whole with
     the mutant's verdict carried out. Whether the original was read
     before the try is what the answers' records hold (Reuse.v). *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import RefusalModel RefusalBounds.
From Catalogue Require Library.
Import ListNotations.

Lemma computes join rule n s p r s1 :
  eval join rule false n s p = Some (r, s1) -> run join rule s p r s1.
Proof. apply (budget_only_refuses join rule false eq_refl n). Qed.

Ltac runs := apply (computes _ _ 1000); vm_compute; reflexivity.

Definition by_law := Library.by_law.
Definition told_once := Library.told_once.
Definition empty := State [] 0 [] [] [].

(* ------------------------------------------------------------- 4.3 *)

Definition unknown_u := 840.
Definition head_after := 1.
Definition head_h := 1.

(* The head ?u has once solved: constructor 1 gives h, 2 and 3 others. *)
Definition heads (q : nat) : prog :=
  if Nat.eqb q head_after then
    Ask (Fact unknown_u) (fun r => match r with Ok v => Ret (Ok (v / 3)) | other => Ret other end)
  else Ret (Wrong 0).

Definition trial (c : nat) : prog :=
  Tell unknown_u (told_once c) (fun _ =>
    Ask (Ruled head_after) (fun r => match r with Ok h => Ret (Wrong (S h)) | other => Ret other end)).

Fixpoint probing (cs found : list nat) : prog :=
  match cs with
  | [] => match found with
          | [c] => Tell unknown_u (told_once c) (fun _ => Ret (Ok c))
          | _ => Ret (Wrong 9)
          end
  | c :: rest =>
      Attempt (trial c) (fun r => match r with
        | Wrong (S h) => probing rest (if Nat.eqb h head_h then c :: found else found)
        | _ => probing rest found
        end)
  end.

Theorem probe :
  run by_law heads empty (probing [1; 2; 3] []) (Ok 1) (State [(unknown_u, told_once 1)] 0 [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------ 12.1 *)

Definition comparison := 2.
Definition diagnostic := 850.
Definition place := 4.
Definition nat_type := 7.
Definition bool_type := 8.

(* Equal(Nat, Bool) at a place refuses with the place and both types. *)
Definition comparing (q : nat) : prog :=
  if Nat.eqb q comparison then Ret (Wrong (100 * place + 10 * nat_type + bool_type)) else Ret (Wrong 0).

Definition driver : prog :=
  Attempt (Ask (Ruled comparison) Ret) (fun r => match r with
    | Wrong why => Tell diagnostic (told_once why) (fun _ => Ret (Ok 0))
    | other => Ret other
    end).

Theorem refusal_is_data :
  run by_law comparing empty driver (Ok 0) (State [(diagnostic, told_once 478)] 0 [] [] []) /\
  run by_law comparing empty (Ask (TypeAt 0) Ret) (Wrong no_entry) empty /\
  run by_law (fun q => Ask (Ruled q) Ret) empty (Ask (Ruled 5) Ret) (Wrong asks_itself) empty.
Proof. repeat split; runs. Qed.

(* ------------------------------------------------------------ 14.2 *)

Definition reached := State [(860, told_once 1)] 0 [] [] [].

(* The mutant's walk tells what it finds and gives its verdict. *)
Definition mutant : prog := Tell 861 (told_once 2) (fun _ => Ask (Fact 860) (fun r =>
  match r with Ok v => Ret (Wrong (S (v / 3))) | other => Ret other end)).

Theorem oracle_try :
  run by_law (fun _ => Ret (Wrong 0)) reached
    (Attempt mutant (fun r => match r with Wrong (S verdict) => Ret (Ok verdict) | other => Ret other end))
    (Ok 1) reached.
Proof. runs. Qed.
