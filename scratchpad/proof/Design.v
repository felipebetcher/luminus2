(* The design the proofs settle on: what an implementation follows.

   One store, question -> answer. A rule is a tree of interactions the
   engine does not look inside. This file is the whole of the design; the
   theorems over it are in the files that import it.

   One principle holds it together.
   - Work propagates without choosing. A rule reads only what is final
     (`Final`) or what only grows (`AtLeast`), and a read that cannot
     answer yet waits, a guard as much as any read. A tell stands only on
     a fact made inside the innermost frame (an attempt), so whether it is
     refused is decided by that frame's own work, whatever ran before.
   - A choice is made only where nothing else can move, in an order the
     text fixes. A check of a question of a later stage is kept, and run
     where the frame's propagation is done and nothing it keeps waits on a
     fact from outside: the least stage first, then the earliest place.
     Its attempts are trials of the frame: they may fill the frame's open
     cells, and they see the refusals of the work that filling wakes.
   - A block's facts leave when its try is kept. A frame sets aside the
     checks kept outside it and wakes them when it ends kept; a block's try
     is the frame its question's rule opens, so other blocks see its facts
     then, and they do not change after. A try that waits on another
     block's fact stops; the conductor's check of the block is kept on
     that fact, and that block's commit takes the try up again, whole. *)
From Stdlib Require Import List Arith.
From Stdlib Require Cantor.
Import ListNotations.

(* ------------------------------------------------------------ results *)

(* A refusal carries data: the question's own (a summary, a diagnostic,
   a verdict), or the engine's reason. *)
Inductive result := Ok (v : nat) | Refused (carried : nat).

(* A stop says where it stopped, and no rule receives one. A wait names
   the fact it waits on; a conflict names what was refused (a fact, or the
   kind of a question checked), the value (told, or the answer the check
   expected) and the place of the tell or check. An attempt sees a
   conflict as one fixed refusal (`conflicted`): which of two tells is the
   refused one follows the order they ran in, so no continuation may act
   on it. A part that must report its failure gives the failure as its
   answer, and whoever gathers the parts joins them (Parts.v). *)
Inductive stop := Waits (f : nat) | Bounded | Conflict (subject value : nat) (at_ : list nat).

Inductive outcome := Gives (r : result) | Stops (s : stop).

(* A fact is owned by one block, or it is a hole's filling. The store
   keys both by one number (`fact_code`), the two kinds apart. *)
Inductive fact := Owned (block n : nat) | Made (name : nat).
Definition fact_code (f : fact) : nat :=
  match f with Owned b n => 2 * Cantor.to_nat (b, n) | Made n => S (2 * n) end.
Definition fact_of_code (k : nat) : fact :=
  if Nat.odd k then Made (Nat.div2 k) else let (b, n) := Cantor.of_nat (Nat.div2 k) in Owned b n.

(* The engine's own reasons for refusing, each its own datum. *)
Definition no_entry := 1.       (* no variable open at that level *)
Definition conflicted := 2.     (* the attempt's body met a conflict *)
Definition put_refused := 3.    (* a refinement of what is already known *)
Definition asks_itself := 4.    (* a question that asks itself and assumes nothing *)
Definition not_yet := 5.        (* a question of a later stage is checked, not asked *)
Definition not_passed := 6.     (* an answer that does not pass what its question asks of every answer *)

(* ------------------------------------------------------------- facts *)

(* A fact improves by its own join. Some of its answers are final: the
   join takes nothing above them. Sealing a fact is telling it a final
   answer, so it is a tell, not a verb. A hole's filling is a fact whose
   every answer is final. A set that many rules add to is not told from
   each of them: it travels up in answers, and the rule at the boundary
   joins what its parts gave (Parts.v, `told_is_forced`). *)

(* --------------------------------------------------------- the state *)

Record binding := Binding { type_ : nat; value : option nat; known : option nat }.

(* A check kept: the question, the answer told of it, the fact it waits
   on, and where it was told: the scope, the contexts and the questions
   open, so that it runs again as it would have run then, whoever wakes
   it. A check of a later stage that waits on nothing is ready (`on` is
   None): it runs where its frame chooses. A kept check is woken only
   under the frame it was kept in (the frame sets aside what was kept
   before it, and settles what it keeps), so it holds no frame of its
   own. The checks kept are held here, in one place, so that no rule can
   forget to wake one. *)
Record pending := Pending { of_question : nat; told_answer : nat; on : option nat; at_scope : list binding;
                            at_forces : list (nat * option nat); at_open : list (nat * option nat);
                            of_uses : list nat; at_place : list nat }.

Record state := State {
  facts : list (nat * nat);          (* the latest entry of a fact holds *)
  place : list nat;                  (* the steps the rule being run has taken, then the places of the asks above *)
  scope : list binding;              (* the open variables, outermost first *)
  forces : list (nat * option nat);  (* the context in force of each slot *)
  open : list (nat * option nat);    (* questions being answered, with what each assumes *)
  waiting : list pending;            (* checks kept *)
  mark : list nat;                   (* where the innermost frame began; [] where none is open *)
}.

(* ------------------------------------------------- what can be asked *)

(* A cell is a hole, which is filled once, or a name, which is an
   identity only. *)
Inductive cell_kind := Hole | Name.

Inductive question :=
  | AtLeast (f : fact) (v : nat)  (* go on once the fact says at least v; it gives nothing more *)
  | Final (f : fact)            (* the fact's final answer; wait until it has one *)
  | Ruled (q : nat) (uses : list nat)  (* a question a rule answers: its kind and canonical form,
                                          and the asker's variables it mentions, in order of use *)
  | Depth                       (* how many variables the rule sees: its question cannot count them by
                                   asking, since it does not know where it stands *)
  | TypeAt (level : nat)
  | ValueAt (level : nat)
  | KnownAt (level : nat)
  | InForce (slot : nat)
  | NewCell (kind : cell_kind).  (* make a hole (fresh at every ask) or a name (one per question) *)

(* "Is the fact told yet?" is no reading: its "no" is not final. Waiting
   for a "yes" is `AtLeast` with the join's unit. A default needs no such
   reading either: it is a trial that tells the value, which conflicts and
   is taken back where the cell was told otherwise. *)

Inductive put :=
  | Bind (type_ : nat)
  | Define (type_ value : nat)
  | Refine (level value : nat)  (* only where nothing is known of it *)
  | Context (slot : nat) (value : option nat).

Inductive prog :=
  | Ret (r : result)
  | Ask (q : question) (k : result -> prog)
  | Tell (f : fact) (v : nat) (k : prog)
  | Check (q : nat) (uses : list nat) (a : nat) (k : prog)   (* the answer q must have: checked now,
                                                kept where it waits, or kept until its stage *)
  | Put (p : put) (body : prog) (k : result -> prog)
  | Attempt (body : prog) (k : result -> prog).  (* the body, taken back where it refuses or
                                                    conflicts: the one place a conflict is seen *)

(* ---------------------------------------- what a question declares *)

(* `One`: the most precise rule that names the subject (Laws.v). `Every`,
   in two forms, each the same in any order of the listing:
   - a veto (its answer is the join's unit or a refusal, as `Valid`) runs
     as a check of a question its own feature owns, decided when it runs
     (rules/DRestrict.v);
   - a contribution: first every contribution's question is checked with
     the join's unit as the answer told, so each one that waits is kept
     and none is lost behind another's wait; then each is asked and the
     answers joined, a refusal over a wait over the joined answers
     (rules/Listing.v, `outcomes_order_free`). This asks of the join that
     its unit change nothing (`join_of b unit = Some b`).
   The dispatch from a listing is rules/DRules.v, `rule_of`; a guard is a
   `Final` read in the rule's program, so a guard whose fact is not final
   waits, and only a final "no" falls through to the next rule.
   The stage orders choosing: 0 is propagation; a question of a later
   stage is a choice, run by its frame (`labels`). A feature declares it,
   as an ordered key, so a feature adds a stage without the engine
   changing. *)
Inductive law := One | Every.

Record declared := Declared {
  law_of : law;                      (* the most precise rule, or every rule joined *)
  join_of : nat -> nat -> option nat;(* two answers to one question; None refuses *)
  passes : nat -> bool;              (* what every answer, whichever rule gave it, passes *)
  assumed : option nat;              (* what it assumes of itself in a cycle; None refuses *)
  stage : nat;                       (* when it runs: 0 propagates, a later one chooses *)
}.

(* ---------------------------------------------------- the operations *)

Fixpoint find {A} (l : list (nat * A)) (k : nat) : option A :=
  match l with [] => None | (k', v) :: rest => if Nat.eqb k k' then Some v else find rest k end.

Definition code (o : option nat) : nat := match o with None => 0 | Some v => S v end.

(* What a fact's join and its final answers must satisfy: the join takes
   nothing above a final answer. The author of each fact makes it true;
   a theorem that needs it names it. *)
Definition final_is_kept (improve : nat -> nat -> nat -> option nat) (final : nat -> nat -> bool) :=
  forall f v w u, final f v = true -> improve f v w = Some u -> u = v.

(* The laws of a fact's join, as a partial operation (`None` refuses):
   it is idempotent and commutative, which the engine can check on the
   values it meets, and associative, which only the author can promise.
   From them (DCore.v): `up` (how far up its join a fact is) is a
   reflexive and transitive order, the join is the least upper bound, and
   a join refuses only where no common upper bound exists, so a conflict
   stays a conflict higher up. *)
Definition up (improve : nat -> nat -> nat -> option nat) (f a b : nat) := improve f a b = Some b.
Definition join_laws (improve : nat -> nat -> nat -> option nat) :=
  (forall f a, improve f a a = Some a) /\
  (forall f a b, improve f a b = improve f b a) /\
  (forall f a b c, match improve f a b with Some x => improve f x c | None => None end =
                   match improve f b c with Some y => improve f a y | None => None end).

Section Design.
Variable improve : nat -> nat -> nat -> option nat.  (* each fact's own join; None refuses *)
Variable final : nat -> nat -> bool.                (* each fact's final answers *)
(* The cells a value mentions, as the terms give them (terms/). *)
Variable cells_of : nat -> list nat.
(* What a feature may name, and the four kinds of feature by the shape of
   their rules, are in rules/: an extension (its rules name only what it
   owns), a restriction (it only refuses), a relaxation (it answers more
   to questions used only as checks), and alternatives (two owners of one
   question, of which a language takes one). *)
(* The rule for a question, chosen by its kind; what it reads it asks. *)
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Definition at_least (f v w : nat) := match improve f v w with Some u => Nat.eqb u w | None => false end.

(* `AtLeast` reads the order of the join: a lemma, not a law. *)
Lemma at_least_reads_up f v w : at_least f v w = true <-> up improve f v w.
Proof.
  unfold at_least, up. destruct (improve f v w) as [u|]; split; intros H; try discriminate.
  - apply Nat.eqb_eq in H. subst. reflexivity.
  - inversion H. apply Nat.eqb_refl.
Qed.

Definition entry (s : state) (level : nat) (see : binding -> nat) : result :=
  match nth_error (scope s) level with Some b => Ok (see b) | None => Refused no_entry end.

Definition with_place s p := State (facts s) p (scope s) (forces s) (open s) (waiting s) (mark s).

(* A cell is named by what made it.
   - A place is the steps the rule being run has taken (each cell made and
     each question asked is one), then the places of the asks above it,
     innermost first: the question asked at place `h :: t` runs at
     `0 :: h :: t`, and its asker goes on at `S h :: t`.
   - A name is the key of the question that makes it and its step in that
     question's rule. Two asks of one question make the same names, in
     any block. A name tells nothing: what a question would tell of its
     own name is a function of its key, so it is the question's answer,
     and whoever holds the name asks the question again. A tell of a name
     is a conflict (`made_inside`). Where two occurrences need two names,
     the questions that make them differ in their keys.
   - A hole is fresh at every ask: named by its block and its place inside
     the block (the conductor's step, which follows the order of blocks,
     left out). Two asks of one question share no hole, so one asker's
     filling decides nothing of the other's (terms/Kept.v,
     `askers_share_no_hole`).
   No count of the whole run is in a name, so a cell has one name in
   every order of waking and on every thread. A rule holds a cell only by
   identity: it compares names and passes them on, and computes nothing
   from one. That is what lets an answer kept with its holes be taken
   again with fresh ones (terms/Kept.v); it is a hypothesis of that
   theorem, which the types of an implementation hold when a cell is an
   opaque handle.
   The engine runs a program only as the rule of a question asked, so
   every cell has a question on its path. A conductor's own program is
   checks of its blocks' questions, in no frame, and makes no cell: it
   goes on past a block that waits, and no order of its checks is a part
   of the design. A block's rule is its try: an attempt of the block's
   work, whose verdict is the question's answer. *)
Fixpoint path_code (path : list nat) : nat :=
  match path with [] => 0 | q :: rest => S (Cantor.to_nat (q, path_code rest)) end.
(* `path_code` read back: each step takes at least one off the number,
   so the number bounds the steps. *)
Fixpoint path_of (fuel n : nat) : list nat :=
  match fuel, n with
  | S fuel, S m => let (q, r) := Cantor.of_nat m in q :: path_of fuel r
  | _, _ => []
  end.
Definition path_of_code (n : nat) : list nat := path_of n n.
Definition maker (s : state) : list nat := map fst (open s).
(* The block of a path is its outermost question: the one the conductor
   asked for the block. *)
Fixpoint outermost (p : list nat) : option nat :=
  match p with [] => None | [h] => Some h | _ :: t => outermost t end.
Definition advance (p : list nat) : list nat := match p with h :: t => S h :: t | [] => [1] end.
Definition here (p : list nat) : nat := match p with h :: _ => h | [] => 0 end.
(* A place inside its block: the conductor's step, the last, left out. *)
Definition block_place (p : list nat) : list nat := firstn (pred (length p)) p.
Definition cell_name (kind : cell_kind) (keys place : list nat) : nat :=
  match kind with
  | Name => Cantor.to_nat (0, Cantor.to_nat (code (hd_error keys), here place))
  | Hole => Cantor.to_nat (S (code (outermost keys)), path_code (block_place place))
  end.

(* Whether place `p` was reached at or after mark `m`, inside the rule
   that ran at `m`: cut to `m`'s depth, it has `m`'s tail and a step at
   least `m`'s. *)
Fixpoint same_path (a b : list nat) : bool :=
  match a, b with [], [] => true | x :: a, y :: b => Nat.eqb x y && same_path a b | _, _ => false end.
Definition at_or_after (p m : list nat) : bool :=
  match m with
  | [] => true
  | h :: t =>
      Nat.leb (length m) (length p) &&
      match skipn (length p - length m) p with h' :: t' => Nat.leb h h' && same_path t' t | [] => false end
  end.

(* A tell stands only on a fact made inside the innermost frame. A block
   owns its facts, made as its try begins. A block's rule is its try: the
   frame it opens before any other step. Opening a frame is a step, so
   that frame's mark is the first step of the block's rule, and no frame
   opened inside it has that mark. The block's facts are told there: in
   no frame inside the try, and in no frame at all outside it. A hole is
   made at its place. So each fact has one teller, and a block's facts
   reach the others at its commit, never at the tell. *)
Definition made_inside (s : state) (f : fact) : bool :=
  let m := block_place (mark s) in
  match f with
  | Owned b _ => Nat.eqb (code (outermost (maker s))) (S b) && Nat.eqb (length m) 1 && Nat.eqb (here m) 1
  | Made n =>
      let (k, p) := Cantor.of_nat n in
      Nat.eqb k (S (code (outermost (maker s)))) && at_or_after (path_of_code p) m
  end.

(* What the engine answers itself; None where the question is a rule's. *)
Definition reading (s : state) (q : question) : option (outcome * state) :=
  match q with
  | AtLeast f v =>
      Some (match find (facts s) (fact_code f) with
            | Some w => if at_least (fact_code f) v w then Gives (Ok 0) else Stops (Waits (fact_code f))
            | None => Stops (Waits (fact_code f))
            end, s)
  | Final f =>
      Some (match find (facts s) (fact_code f) with
            | Some w => if final (fact_code f) w then Gives (Ok w) else Stops (Waits (fact_code f))
            | None => Stops (Waits (fact_code f))
            end, s)
  | Ruled _ _ => None
  | Depth => Some (Gives (Ok (length (scope s))), s)
  | TypeAt l => Some (Gives (entry s l type_), s)
  | ValueAt l => Some (Gives (entry s l (fun b => code (value b))), s)
  | KnownAt l => Some (Gives (entry s l (fun b => code (known b))), s)
  | InForce c => Some (Gives (Ok (match find (forces s) c with Some o => code o | None => 0 end)), s)
  | NewCell kind => Some (Gives (Ok (cell_name kind (maker s) (place s))), with_place s (advance (place s)))
  end.

(* Telling a fact joins; the join refuses what a final answer does not
   hold. *)
Definition tell_fact (s : state) (f v : nat) : option state :=
  match find (facts s) f with
  | None => Some (State ((f, v) :: facts s) (place s) (scope s) (forces s) (open s) (waiting s) (mark s))
  | Some w =>
      match improve f w v with
      | None => None
      | Some u => if Nat.eqb u w then Some s
                  else Some (State ((f, u) :: facts s) (place s) (scope s) (forces s) (open s) (waiting s) (mark s))
      end
  end.

(* What a block owns leaves it, so it mentions no hole: a hole is fresh
   at every ask, so a rule that told one into an owned fact would tell
   another value at its next ask. It is refused at its first tell. *)
Definition is_hole (n : nat) : bool := Nat.ltb 0 (fst (Cantor.of_nat n)).
Definition holds_no_hole (f : fact) (v : nat) : bool :=
  match f with Owned _ _ => negb (existsb is_hole (cells_of v)) | Made _ => true end.

(* A tell: refused where the fact was made outside the frame, where an
   owned fact would mention a hole, or where its join refuses. *)
Definition told (s : state) (f : fact) (v : nat) : option state :=
  if andb (made_inside s f) (holds_no_hole f v) then tell_fact s (fact_code f) v else None.

Fixpoint set_nth {A} (l : list A) (n : nat) (a : A) : list A :=
  match l, n with [] , _ => [] | _ :: rest, 0 => a :: rest | x :: rest, S n => x :: set_nth rest n a end.

Definition with_scope s c := State (facts s) (place s) c (forces s) (open s) (waiting s) (mark s).

Definition enter (p : put) (s : state) : option state :=
  match p with
  | Bind t => Some (with_scope s (scope s ++ [Binding t None None]))
  | Define t v => Some (with_scope s (scope s ++ [Binding t (Some v) None]))
  | Refine l v =>
      match nth_error (scope s) l with
      | Some (Binding t d None) => Some (with_scope s (set_nth (scope s) l (Binding t d (Some v))))
      | _ => None
      end
  | Context c v => Some (State (facts s) (place s) (scope s) ((c, v) :: forces s) (open s) (waiting s) (mark s))
  end.

(* At the end of an extent what was in force around comes back. *)
Definition restore (s s1 : state) :=
  State (facts s1) (place s1) (scope s) (forces s) (open s) (waiting s1) (mark s1).

(* Taking back a failed body: the log of facts and the checks kept are
   cut to their marks; cells made stay made. *)
Definition undo (s s1 : state) :=
  State (skipn (length (facts s1) - length (facts s)) (facts s1)) (place s1)
        (scope s1) (forces s1) (open s1) (waiting s) (mark s1).

(* A question's rule starts its steps at the asker's place; the asker
   goes on one step further when the question is answered. *)
Definition opened (q : nat) (a : option nat) (s : state) :=
  State (facts s) (0 :: place s) (scope s) (forces s) ((q, a) :: open s) (waiting s) (mark s).
Definition closed (s s1 : state) :=
  State (facts s1) (advance (place s)) (scope s) (forces s1) (open s) (waiting s1) (mark s).
(* After a woken check, the waker goes on where it was. *)
Definition back (s s1 : state) :=
  State (facts s1) (place s) (scope s) (forces s) (open s) (waiting s1) (mark s).

(* A question does not know where it stands. It names the asker's
   variables it mentions, by the asker's positions, in order of first
   use; its rule runs on exactly those, in that order (its view), then
   on the ones it binds. So `TypeAt i` in a rule reads the i-th variable
   its question uses, and nothing reads the asker's levels. The asker
   chose the names, so it reads the answer back by them (terms/,
   `canonical_translated_back`); an answer is over the view only. Of the
   names, terms/ asks two things: they are closed under the types of the
   variables they hold, each type mentioning only variables before it
   (the view is a telescope), and a key across runs also numbers the
   cells the question mentions (`canonical_renamed`).
   A question is its key: its kind and form, and the whole binding of
   each variable of its view (type, definition, what is known), so a
   question asked under a refinement is another question. Questions
   open, cycles and names go by the key; the rule and the declaration by
   the kind. *)
Fixpoint view_of (sc : list binding) (uses : list nat) : option (list binding) :=
  match uses with
  | [] => Some []
  | l :: rest => match nth_error sc l, view_of sc rest with Some b, Some v => Some (b :: v) | _, _ => None end
  end.
Definition binding_code (b : binding) : nat := Cantor.to_nat (type_ b, Cantor.to_nat (code (value b), code (known b))).
Definition key_of (q : nat) (view : list binding) : nat := Cantor.to_nat (q, path_code (map binding_code view)).
Definition viewed (s : state) (view : list binding) := State (facts s) (place s) view (forces s) (open s) (waiting s) (mark s).

(* The stage of the work being run: that of the innermost question open.
   An attempt opened in work of a later stage is a trial of its frame. *)
Definition stage_of_key (k : nat) : nat := stage (declare (fst (Cantor.of_nat k))).
Definition staged (s : state) : bool :=
  match open s with (k, _) :: _ => Nat.ltb 0 (stage_of_key k) | [] => false end.
(* A question of a later stage is not asked: it is checked, and its
   frame runs it when it chooses. *)
Definition asked_now (q : question) : bool :=
  match q with Ruled k _ => Nat.eqb (stage (declare k)) 0 | _ => true end.

(* Which kept check is which: its place. Each check takes a step, so no
   two checks kept at once share a place; a check woken and kept again
   stands at the place it had. Taking a check out, and asking whether a
   check is still kept, both go by this one notion. *)
Definition same_check (c c' : pending) : bool := same_path (at_place c) (at_place c').
Fixpoint remove_one (c : pending) (l : list pending) : list pending :=
  match l with [] => [] | x :: rest => if same_check x c then rest else x :: remove_one c rest end.
(* Still kept, and on the same fact: a nested waking may have run the
   check already, and left it kept on another fact or not at all. *)
Definition still_kept (s : state) (c : pending) : bool :=
  existsb (fun x => andb (same_check x c) (Nat.eqb (code (on x)) (code (on c)))) (waiting s).

Definition keep (s : state) (c : pending) :=
  State (facts s) (place s) (scope s) (forces s) (open s) (c :: waiting s) (mark s).

(* A frame: its body runs with the checks kept before it set aside, so no
   tell of the body reaches them, and with its mark at its place, one
   step on: opening a frame is a step, so no two frames share a mark. It must
   settle: what it keeps is run or chosen before it ends (`labels`), and
   where a check it kept still waits, it stops with that wait. A kept
   frame puts back what it set aside and wakes the checks that wait on a
   fact it told: for a block's try, the moment its facts reach the other
   blocks. A refused frame is taken back
   whole. A trial opens no frame: its body runs among the frame's checks
   and under its mark, and only taking it back is the attempt's. *)
Definition framed (s : state) :=
  State (facts s) (advance (place s)) (scope s) (forces s) (open s) [] (advance (place s)).
Definition rejoined (s s1 : state) :=
  State (facts s1) (place s1) (scope s1) (forces s) (open s1) (waiting s) (mark s).
(* What a kept frame wakes: the checks set aside that wait on a fact
   whose answer the frame changed. It reads answers, as every rule does,
   never the log: a fact's answer changes exactly where the frame told
   it, so an implementation finds these checks from what was told. By C1
   that is none for a frame inside a block; for a block's try it is the
   readers of its facts. *)
Definition committed (s s1 : state) : list pending :=
  if staged s then []
  else filter (fun c => match on c with
                        | Some f => negb (Nat.eqb (code (find (facts s1) f)) (code (find (facts s) f)))
                        | None => false
                        end) (waiting s).

(* The checks waiting on a fact, to be woken. *)
Definition woken (s : state) (f : nat) :=
  filter (fun c => match on c with Some g => Nat.eqb g f | None => false end) (waiting s).

(* A kept check is run again in the scope and contexts it was told in. *)
Definition rescope (s : state) (c : pending) :=
  State (facts s) (at_place c) (at_scope c) (at_forces c) (at_open c) (remove_one c (waiting s)) (mark s).
(* A check of a later stage, woken, is ready again: it runs when chosen. *)
Definition item_stage (c : pending) : nat := stage (declare (of_question c)).
Definition readied (s : state) (c : pending) :=
  State (facts s) (place s) (scope s) (forces s) (open s)
        (Pending (of_question c) (told_answer c) None (at_scope c) (at_forces c) (at_open c) (of_uses c) (at_place c)
         :: remove_one c (waiting s)) (mark s).

(* Choosing: of the ready checks, the least stage, then the earliest
   place in the text (a place read outermost first). *)
Fixpoint earlier (p p' : list nat) : bool :=
  match p, p' with
  | [], _ :: _ => true
  | h :: t, h' :: t' => Nat.ltb h h' || (Nat.eqb h h' && earlier t t')
  | _, _ => false
  end.
Definition before (c c' : pending) : bool :=
  Nat.ltb (item_stage c) (item_stage c') ||
  (Nat.eqb (item_stage c) (item_stage c') && earlier (rev (at_place c)) (rev (at_place c'))).
Fixpoint next_item (l : list pending) : option pending :=
  match l with
  | [] => None
  | c :: rest =>
      match on c, next_item rest with
      | None, Some c' => if before c' c then Some c' else Some c
      | None, None => Some c
      | Some _, r => r
      end
  end.
(* A frame chooses only where nothing it keeps waits on a fact made
   outside it: such a fact may still be told, and change what the frame's
   propagation gives. *)
Fixpoint waits_outside (s : state) (l : list pending) : option nat :=
  match l with
  | [] => None
  | c :: rest =>
      match on c with
      | Some f => if made_inside s (fact_of_code f) then waits_outside s rest else Some f
      | None => waits_outside s rest
      end
  end.
Fixpoint first_wait (l : list pending) : option nat :=
  match l with [] => None | c :: rest => match on c with Some f => Some f | None => first_wait rest end end.
(* Where a frame stops choosing: it waits on outside, or nothing is ready
   and something still waits. *)
Definition blocked (s : state) : option nat :=
  match waits_outside s (waiting s) with
  | Some f => Some f
  | None => match next_item (waiting s) with Some _ => None | None => first_wait (waiting s) end
  end.

(* What a run throws away must have settled. A refusal taken back, or a
   round run again, is final only where no check kept by that run still
   waits on a fact that lives on: such a check gave its rule `Ok 0` while
   it waited, and with that fact told sooner it would have run and could
   have refused. A check that waits on a hole made inside what is thrown
   away is thrown away with it: nothing that goes on holds that hole, so
   nothing can fill it, and waiting on it would wait for ever.
   `kept_inside start q o` finds a check kept while `q`, whose rule began
   at the place `start`, was answered on top of the questions `o`, at any
   depth inside it, and gives the fact it waits on, where that fact was
   not made since `start`. A check of a later stage the run kept is taken
   back with it, before its frame could choose it. *)
Definition made_since (start : list nat) (f : nat) : bool :=
  match fact_of_code f with
  | Made n => let (k, p) := Cantor.of_nat n in Nat.ltb 0 k && at_or_after (path_of_code p) (block_place start)
  | Owned _ _ => false
  end.
Fixpoint same_open (o o' : list (nat * option nat)) : bool :=
  match o, o' with
  | [], [] => true
  | (q, a) :: o, (q', a') :: o' => Nat.eqb q q' && Nat.eqb (code a) (code a') && same_open o o'
  | _, _ => false
  end.
Definition inside (q : nat) (o : list (nat * option nat)) (c : pending) : bool :=
  match skipn (length (at_open c) - S (length o)) (at_open c) with
  | (q', _) :: rest => Nat.leb (S (length o)) (length (at_open c)) && Nat.eqb q' q && same_open rest o
  | [] => false
  end.
Fixpoint kept_inside (start : list nat) (q : nat) (o : list (nat * option nat)) (l : list pending) : option nat :=
  match l with
  | [] => None
  | c :: l =>
      match on c with
      | Some f => if andb (inside q o c) (negb (made_since start f)) then Some f else kept_inside start q o l
      | None => kept_inside start q o l
      end
  end.

Definition refused (r : result) := match r with Refused _ => true | Ok _ => false end.

(* A check's answer: what was asked joined with what was told is what
   was told. *)
Definition agrees (q a : nat) (r : result) : bool :=
  match r with Ok b => match join_of (declare q) b a with Some c => Nat.eqb c b | None => false end | Refused _ => false end.

(* ------------------------------------------------------- running *)

(* A program run from a state ends with an outcome and a state. A stop
   passes through every continuation, attempt and extent; no rule
   receives it. *)
Inductive run : state -> prog -> outcome -> state -> Prop :=
  | run_ret s r : run s (Ret r) (Gives r) s
  | run_ask s q k r s1 o s2 :
      asked_now q = true -> asked s q (Gives r) s1 -> run s1 (k r) o s2 -> run s (Ask q k) o s2
  | run_ask_stops s q k t s1 : asked_now q = true -> asked s q (Stops t) s1 -> run s (Ask q k) (Stops t) s1
  | run_ask_not_yet s q k o s1 :
      asked_now q = false -> run (with_place s (advance (place s))) (k (Refused not_yet)) o s1 -> run s (Ask q k) o s1
  | run_tell s f v k s1 s2 o s3 :
      told s f v = Some s1 -> wake s1 (woken s1 (fact_code f)) (Gives (Ok 0)) s2 -> run s2 k o s3 ->
      run s (Tell f v k) o s3
  | run_tell_wake_stops s f v k s1 t s2 :
      told s f v = Some s1 -> wake s1 (woken s1 (fact_code f)) (Stops t) s2 -> run s (Tell f v k) (Stops t) s2
  | run_tell_refused s f v k :
      told s f v = None -> run s (Tell f v k) (Stops (Conflict (fact_code f) v (place s))) s
  | run_check s q us a k s1 o s2 :
      stage (declare q) = 0 -> checked s q us a (Gives (Ok 0)) s1 -> run s1 k o s2 -> run s (Check q us a k) o s2
  | run_check_stops s q us a k t s1 :
      stage (declare q) = 0 -> checked s q us a (Stops t) s1 -> run s (Check q us a k) (Stops t) s1
  | run_check_later s q us a k o s1 :
      0 < stage (declare q) ->
      run (keep (with_place s (advance (place s))) (Pending q a None (scope s) (forces s) (open s) us (place s))) k o s1 ->
      run s (Check q us a k) o s1
  | run_put s p body k s0 r s1 o s2 :
      enter p s = Some s0 -> run s0 body (Gives r) s1 -> run (restore s s1) (k r) o s2 ->
      run s (Put p body k) o s2
  | run_put_stops s p body k s0 t s1 :
      enter p s = Some s0 -> run s0 body (Stops t) s1 -> run s (Put p body k) (Stops t) (restore s s1)
  | run_put_refused s p body k o s2 :
      enter p s = None -> run s (k (Refused put_refused)) o s2 -> run s (Put p body k) o s2
  | run_attempt_ok s body k v s1 s2 o s3 :
      tried s body (Gives (Ok v)) s1 -> wake s1 (committed s s1) (Gives (Ok 0)) s2 ->
      run s2 (k (Ok v)) o s3 -> run s (Attempt body k) o s3
  (* A check kept outside the frame that refuses as the frame ends is a
     conflict of the work around it: the frame is kept, and the frame
     around it sees the conflict. *)
  | run_attempt_wake_stops s body k v s1 t s2 :
      tried s body (Gives (Ok v)) s1 -> wake s1 (committed s s1) (Stops t) s2 -> run s (Attempt body k) (Stops t) s2
  | run_attempt_refused s body k d s1 o s2 :
      tried s body (Gives (Refused d)) s1 -> run (undo s s1) (k (Refused d)) o s2 -> run s (Attempt body k) o s2
  | run_attempt_conflict s body k a b p s1 o s2 :
      tried s body (Stops (Conflict a b p)) s1 -> run (undo s s1) (k (Refused conflicted)) o s2 ->
      run s (Attempt body k) o s2
  | run_attempt_stops s body k t s1 :
      tried s body (Stops t) s1 -> (forall a b p, t <> Conflict a b p) ->
      run s (Attempt body k) (Stops t) (undo s s1)

(* An attempt's body: a trial runs it among the frame's work; a frame
   runs it set apart, then chooses what it kept, and puts back what it
   set aside. *)
with tried : state -> prog -> outcome -> state -> Prop :=
  | tried_trial s body o s1 :
      staged s = true -> run s body o s1 -> (forall d, o <> Gives (Refused d)) -> tried s body o s1
  (* A trial that refuses is taken back, and the checks it kept with it.
     Its refusal is final only where none of them waits on a fact made
     outside the frame: with that fact told sooner the check would have
     run, and could have turned the refusal into a conflict. Choosing
     starts with nothing waiting outside, so any such wait is the
     trial's. A wait on the frame's own cells does not stop it: a later
     item may fill them, in the order of the text. *)
  | tried_trial_refused s body d s1 :
      staged s = true -> run s body (Gives (Refused d)) s1 -> waits_outside s1 (waiting s1) = None ->
      tried s body (Gives (Refused d)) s1
  | tried_trial_unsettled s body d s1 f :
      staged s = true -> run s body (Gives (Refused d)) s1 -> waits_outside s1 (waiting s1) = Some f ->
      tried s body (Stops (Waits f)) s1
  | tried_frame s body v s1 o s2 :
      staged s = false -> run (framed s) body (Gives (Ok v)) s1 -> labels s1 o s2 ->
      tried s body (match o with Gives _ => Gives (Ok v) | Stops t => Stops t end) (rejoined s s2)
  (* A body that refuses is taken back whole, and chooses nothing; it
     waits only where a check it kept waits on a fact made outside it. *)
  | tried_frame_refused s body d s1 :
      staged s = false -> run (framed s) body (Gives (Refused d)) s1 -> waits_outside s1 (waiting s1) = None ->
      tried s body (Gives (Refused d)) (rejoined s s1)
  | tried_frame_unsettled s body d s1 f :
      staged s = false -> run (framed s) body (Gives (Refused d)) s1 -> waits_outside s1 (waiting s1) = Some f ->
      tried s body (Stops (Waits f)) (rejoined s s1)
  | tried_frame_stops s body t s1 :
      staged s = false -> run (framed s) body (Stops t) s1 -> tried s body (Stops t) (rejoined s s1)

(* Choosing, where the frame's body is done and its propagation with it:
   the least ready check runs, its trials fill the frame's open cells,
   what they wake runs, and again, until nothing is kept; or the frame
   waits, where something waits on outside or nothing is ready. *)
with labels : state -> outcome -> state -> Prop :=
  | labels_done s : waiting s = [] -> labels s (Gives (Ok 0)) s
  | labels_waits s f : blocked s = Some f -> labels s (Stops (Waits f)) s
  | labels_next s c s1 o s2 :
      waits_outside s (waiting s) = None -> next_item (waiting s) = Some c ->
      checked (rescope s c) (of_question c) (of_uses c) (told_answer c) (Gives (Ok 0)) s1 ->
      labels (back s s1) o s2 -> labels s o s2
  | labels_stops s c t s1 :
      waits_outside s (waiting s) = None -> next_item (waiting s) = Some c ->
      checked (rescope s c) (of_question c) (of_uses c) (told_answer c) (Stops t) s1 ->
      labels s (Stops t) (back s s1)

(* Asking: the engine's readings; a question a rule answers, found by
   its rule and passed by what every answer must pass; a question that
   asks itself gets what it assumes, and is found again from what it
   found, joined, until that changes nothing. *)
with asked : state -> question -> outcome -> state -> Prop :=
  | asked_here s q o s1 : reading s q = Some (o, s1) -> asked s q o s1
  | asked_ruled s q us v r s1 :
      view_of (scope s) us = Some v -> find (open s) (key_of q v) = None ->
      rounds (viewed s v) q (assumed (declare q)) (Gives r) s1 ->
      (refused r = true -> kept_inside (0 :: place s) (key_of q v) (open s) (waiting s1) = None) ->
      asked s (Ruled q us) (Gives (match r with Ok w => if passes (declare q) w then Ok w else Refused not_passed | _ => r end))
        (if refused r then undo s (closed s s1) else closed s s1)
  | asked_ruled_unsettled s q us v d s1 c :
      view_of (scope s) us = Some v -> find (open s) (key_of q v) = None ->
      rounds (viewed s v) q (assumed (declare q)) (Gives (Refused d)) s1 ->
      kept_inside (0 :: place s) (key_of q v) (open s) (waiting s1) = Some c ->
      asked s (Ruled q us) (Stops (Waits c)) (undo s (closed s s1))
  | asked_ruled_stops s q us v t s1 :
      view_of (scope s) us = Some v -> find (open s) (key_of q v) = None ->
      rounds (viewed s v) q (assumed (declare q)) (Stops t) s1 -> asked s (Ruled q us) (Stops t) (undo s (closed s s1))
  (* Every ask is a step, however it is answered. *)
  | asked_cycle s q us v a :
      view_of (scope s) us = Some v -> find (open s) (key_of q v) = Some (Some a) ->
      asked s (Ruled q us) (Gives (Ok a)) (with_place s (advance (place s)))
  | asked_cycle_refused s q us v :
      view_of (scope s) us = Some v -> find (open s) (key_of q v) = Some None ->
      asked s (Ruled q us) (Gives (Refused asks_itself)) (with_place s (advance (place s)))
  | asked_no_view s q us :
      view_of (scope s) us = None -> asked s (Ruled q us) (Gives (Refused no_entry)) (with_place s (advance (place s)))

(* Rounds of a question that may ask itself: run its rule assuming `a`;
   where the answer, joined with `a`, is `a`, it is found; otherwise the
   round is taken back and run again from the joined answer. *)
with rounds : state -> nat -> option nat -> outcome -> state -> Prop :=
  | rounds_found s q a r s1 :
      run (opened (key_of q (scope s)) a s) (rule q) (Gives r) s1 ->
      (match a, r with Some x, Ok v => join_of (declare q) x v = Some x | _, _ => True end) ->
      rounds s q a (Gives r) s1
  | rounds_again s q x v s1 y o s2 :
      run (opened (key_of q (scope s)) (Some x) s) (rule q) (Gives (Ok v)) s1 ->
      join_of (declare q) x v = Some y -> y <> x -> kept_inside (0 :: place s) (key_of q (scope s)) (open s) (waiting s1) = None ->
      rounds s q (Some y) o s2 -> rounds s q (Some x) o s2
  | rounds_unsettled s q x v s1 y c :
      run (opened (key_of q (scope s)) (Some x) s) (rule q) (Gives (Ok v)) s1 ->
      join_of (declare q) x v = Some y -> y <> x -> kept_inside (0 :: place s) (key_of q (scope s)) (open s) (waiting s1) = Some c ->
      rounds s q (Some x) (Stops (Waits c)) s1
  | rounds_stops s q a t s1 : run (opened (key_of q (scope s)) a s) (rule q) (Stops t) s1 -> rounds s q a (Stops t) s1

(* A check: the question is asked now; its answer joined with the one
   told must be the one told, or the run stops in conflict with the
   check's question, the answer told and its place. Where the question
   waits, the check is kept on what it waits on, and the program goes
   on. *)
with checked : state -> nat -> list nat -> nat -> outcome -> state -> Prop :=
  | checked_now s q us a r s1 :
      asked s (Ruled q us) (Gives r) s1 -> agrees q a r = true -> checked s q us a (Gives (Ok 0)) s1
  | checked_fails s q us a r s1 :
      asked s (Ruled q us) (Gives r) s1 -> agrees q a r = false -> checked s q us a (Stops (Conflict q a (place s))) s1
  | checked_kept s q us a f s1 :
      asked s (Ruled q us) (Stops (Waits f)) s1 ->
      checked s q us a (Gives (Ok 0)) (keep (with_place s (advance (place s))) (Pending q a (Some f) (scope s) (forces s) (open s) us (place s)))
  | checked_stops s q us a t s1 :
      asked s (Ruled q us) (Stops t) s1 -> (forall f, t <> Waits f) -> checked s q us a (Stops t) s1

(* Waking: each check of the list is run again, in its own scope and
   contexts, where it is still kept; one a nested waking ran already is
   passed over. A check of a later stage is not run: it is made ready.
   Waking stops at the first stop. *)
with wake : state -> list pending -> outcome -> state -> Prop :=
  | wake_none s : wake s [] (Gives (Ok 0)) s
  | wake_gone s c cs o s1 : still_kept s c = false -> wake s cs o s1 -> wake s (c :: cs) o s1
  | wake_ready s c cs o s1 :
      still_kept s c = true -> 0 < item_stage c -> wake (readied s c) cs o s1 -> wake s (c :: cs) o s1
  | wake_some s c cs s1 o s2 :
      still_kept s c = true -> item_stage c = 0 ->
      checked (rescope s c) (of_question c) (of_uses c) (told_answer c) (Gives (Ok 0)) s1 ->
      wake (back s s1) cs o s2 -> wake s (c :: cs) o s2
  | wake_stops s c cs t s1 :
      still_kept s c = true -> item_stage c = 0 ->
      checked (rescope s c) (of_question c) (of_uses c) (told_answer c) (Stops t) s1 ->
      wake s (c :: cs) (Stops t) (back s s1).

(* ------------------------------------------------- the settled verdict *)

(* What a run says, once what it can decide is decided. A run's answer
   is final only where no check it kept still waits: a kept check gave
   its rule `Ok 0` while it waited and may still refuse. So a run from a
   store with no check kept, ending in outcome `o` and state `s1`, says:
   - `Answered r`: it gave `r` and keeps no check;
   - `Undecided fs`: it stopped on a wait, or ended keeping checks; `fs`
     are the facts they wait on (the fact of the stop first). Telling one
     of them takes the run up again;
   - `Conflicts`: a tell or a check was refused where no attempt saw it;
     it names the first one met;
   - `Stopped`: the budget ran out (DBounds.v), never an answer. *)
Inductive verdict := Answered (r : result) | Undecided (waits_on : list nat)
                   | Conflicts (subject value : nat) (at_ : list nat) | Stopped.

Definition waits_of (cs : list pending) : list nat :=
  flat_map (fun c => match on c with Some f => [f] | None => [] end) cs.

Definition verdict_of (o : outcome) (s1 : state) : verdict :=
  match o, waiting s1 with
  | Gives r, [] => Answered r
  | Gives _, cs => Undecided (waits_of cs)
  | Stops (Waits f), cs => Undecided (f :: waits_of cs)
  | Stops (Conflict a b p), _ => Conflicts a b p
  | Stops Bounded, _ => Stopped
  end.

(* The settled verdict of asking `q` on a store with no check kept. *)
Definition settled_verdict (s : state) (q : nat) (v : verdict) : Prop :=
  waiting s = [] /\ exists o s1, run s (Ask (Ruled q []) Ret) o s1 /\ verdict_of o s1 = v.

End Design.

(* Where a conductor's run starts: nothing told, nothing open, at the
   first step. A place is one step longer than the questions open, which
   `block_place` relies on. *)
Definition at_start : state := State [] [0] [] [] [] [] [].

(* A bound is the budget running out: a stop, made by the engine's count
   of steps, which this relation leaves out (a run with no budget); with
   one, every answer given is the answer without it (DBounds.v). *)
