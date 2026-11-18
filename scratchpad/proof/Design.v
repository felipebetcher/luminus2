(* The design the proofs settle on: what an implementation follows.

   One store, question -> answer. A rule is a tree of interactions the
   engine does not look inside. This file is the whole of the design; the
   theorems over it are in the files that import it.

   What a rule sees of an interaction is a result: an answer, or a
   refusal with what it carries. A tell and a check give their rule no
   result: they stand, or the run stops in conflict. Three outcomes no
   rule sees: a wait (what is needed is not told yet), a bound (the budget
   ran out) and a conflict (a tell or a check refused). Each stops the
   rule where it is; a wait is taken up where the rule is a check (kept
   until what it waits on is told), a bound stops the run, and a conflict
   stops it up to the innermost attempt, which sees it as a refusal. *)
From Stdlib Require Import List Arith.
From Stdlib Require Cantor.
Import ListNotations.

(* One principle holds the rest together: a rule's continuation depends
   only on what is final. A value read while it may still improve, a
   wait, a refusal that later facts could undo: none is something a rule
   may go another way on (Monotone.v, DEffects.v, rules/Trying.v). Whoever
   searches among ways leaves the way it took as the answer of the
   question it asked, so the answer is in the store; a language whose
   rules do not search (the kernel) follows that answer and checks it,
   and there a restriction only refuses (rules/Trying.v,
   `followed_order_free`). The narrowest trying a rule that does not
   search may still do is a yes or no question whose tells stand only
   with yes and tell no more than its no would. *)

(* ------------------------------------------------------------ results *)

(* A refusal carries data: the question's own (a summary, a diagnostic,
   a verdict), or the engine's reason. *)
Inductive result := Ok (v : nat) | Refused (carried : nat).

(* A conflict is seen by an attempt only: whether a tell is refused, and
   which, follows the order things were told in, so no continuation of a
   tell may act on it. An attempt may, because the facts it can conflict
   on are told by one block, whose run is a function of what is final:
   a fact more than one block tells has a join that never refuses (a
   union), and a disagreement in it is a question asked of its final
   value. *)
Inductive stop := Waits (f : nat) | Bounded | Conflict (carried : nat).

(* A fact is named by a feature, or made: a cell. The store keys both by
   one number (`fact_code`), the two kinds apart. *)
Inductive fact := Named (n : nat) | Made (name : nat).
Definition fact_code (f : fact) : nat := match f with Named n => 2 * n | Made n => S (2 * n) end.
Definition fact_of_code (k : nat) : fact := if Nat.odd k then Made (Nat.div2 k) else Named (Nat.div2 k).

Inductive outcome := Gives (r : result) | Stops (s : stop).

(* The engine's own reasons for refusing, each its own datum. *)
Definition no_entry := 1.       (* no variable open at that level *)
Definition tell_refused := 2.   (* the fact's join refuses what is told *)
Definition put_refused := 3.    (* a refinement of what is already known *)
Definition asks_itself := 4.    (* a question that asks itself and assumes nothing *)
Definition check_failed := 5.   (* a check whose answer is not the one told *)
Definition not_passed := 6.     (* an answer that does not pass what its question asks of every answer *)
Definition not_its_block := 7.  (* a tell of a cell another block made *)

(* ------------------------------------------------------------- facts *)

(* A fact improves by its own join. Some of its answers are final: the
   join takes nothing above them. Sealing a fact is telling it a final
   answer, so it is a tell, not a verb, and the refusal of what comes
   after is a law of the join, not a part of the state. A fact told once
   (a cell) is one whose every answer is final. A set that many
   rules add to is not sealed at its boundary, since whoever seals cannot
   read it before it is final; it travels up in answers, and the rule at
   the boundary joins what its parts gave (Parts.v, `told_is_forced`). *)

(* --------------------------------------------------------- the state *)

Record binding := Binding { type_ : nat; value : option nat; known : option nat }.

(* A check kept: the question, the answer told of it, the fact it waits
   on, and where it was told: the scope, the contexts and the questions
   open, so that it runs again as it would have run then, whoever wakes
   it. The checks kept are a fact joined by union;
   held here, in one place, so that no rule can forget to wake one, and
   indexed by the fact each waits on for cost only (running every check
   again until none changes the store gives the same store,
   `every_order_ends_alike`). *)
Record pending := Pending { of_question : nat; told_answer : nat; on : nat; at_scope : list binding;
                            at_forces : list (nat * option nat); at_open : list (nat * option nat);
                            of_uses : list nat; at_place : list nat }.

Record state := State {
  facts : list (nat * nat);          (* the latest entry of a fact holds *)
  place : list nat;                  (* the steps the rule being run has taken, then the places of the asks above *)
  scope : list binding;              (* the open variables, outermost first *)
  forces : list (nat * option nat);  (* the context in force of each slot *)
  open : list (nat * option nat);    (* questions being answered, with what each assumes *)
  waiting : list pending;            (* checks kept: a fact joined by union, held by the engine *)
}.

(* ------------------------------------------------- what can be asked *)

(* A cell is a hole, which may be filled once, or a name, which never is. *)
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

(* "Is the fact told yet?" is no reading. Its "no" is not final: a rule
   that went on from it would answer by the order things ran in. Waiting
   for a "yes" is `AtLeast` with the join's unit. Doing a thing once, such
   as making the one cell of a fact, is a question whose rule does it:
   `Ruled` is answered once and its answer found again, so the cell is
   made once, by the one rule that owns the fact. *)

Inductive put :=
  | Bind (type_ : nat)
  | Define (type_ value : nat)
  | Refine (level value : nat)  (* only where nothing is known of it *)
  | Context (slot : nat) (value : option nat).

Inductive prog :=
  | Ret (r : result)
  | Ask (q : question) (k : result -> prog)
  | Tell (f : fact) (v : nat) (k : prog)
  | Check (q : nat) (uses : list nat) (a : nat) (k : prog)   (* the answer q must have: checked now, or kept; a tell
                                                to the checks kept, held by the engine in one place *)
  | Put (p : put) (body : prog) (k : result -> prog)
  | Attempt (body : prog) (k : result -> prog).  (* the body, taken back where it refuses or
                                                    conflicts: the one place a conflict is seen *)

(* ---------------------------------------- what a question declares *)

(* `One`: the most precise rule that names the subject (Laws.v). `Every`,
   in two forms, each the same in any order of the listing:
   - a veto (its answer is the join's unit or a refusal, as `Valid`) runs
     as a check of a question its own feature owns. It is decided when it
     runs: it passes or refuses, and is not kept, since a veto kept inside
     an attempt leaves it unsettled where the language without the veto
     goes on (rules/DRestrict.v);
   - a contribution: first every contribution's question is checked with
     the join's unit as the answer told, so each one that waits is kept
     and none is lost behind another's wait; then each is asked and the
     answers joined, a refusal over a wait over the joined answers
     (rules/Listing.v, `outcomes_order_free`). This asks of the join that
     its unit change nothing (`join_of b unit = Some b`). A wait stops the
     whole question, which the check around it takes up.
   Run in sequence, the answer would depend on the order
   (`every_depends_on_order`). The dispatch from a listing is
   rules/DRules.v, `rule_of`. *)
Inductive law := One | Every.

Record declared := Declared {
  law_of : law;                      (* the most precise rule, or every rule joined *)
  join_of : nat -> nat -> option nat;(* two answers to one question; None refuses *)
  passes : nat -> bool;              (* what every answer, whichever rule gave it, passes *)
  assumed : option nat;              (* what it assumes of itself in a cycle; None refuses *)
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
   values it meets, and associative, which only the author can promise;
   with `final_is_kept`, which the engine can check when it joins a final
   answer. From them (DCore.v): `up` (how far up its join a fact is) is a
   reflexive and transitive order, the join is the least upper bound, and
   a join refuses only where no common upper bound exists, so a conflict
   stays a conflict higher up. *)
Definition up (improve : nat -> nat -> nat -> option nat) (f a b : nat) := improve f a b = Some b.
(* A fact more than one block tells has a join that never refuses: a
   union, with a disagreement asked as a question of its final value
   (#1036: external symbols, shapes, the admitted blocks). Then a conflict
   on it cannot happen, rather than happening where no attempt sees it. *)
Definition never_refuses (improve : nat -> nat -> nat -> option nat) (f : nat) :=
  forall a b, improve f a b <> None.
Definition join_laws (improve : nat -> nat -> nat -> option nat) :=
  (forall f a, improve f a a = Some a) /\
  (forall f a b, improve f a b = improve f b a) /\
  (forall f a b c, match improve f a b with Some x => improve f x c | None => None end =
                   match improve f b c with Some y => improve f a y | None => None end).

Section Design.
Variable improve : nat -> nat -> nat -> option nat.  (* each fact's own join; None refuses *)
Variable final : nat -> nat -> bool.                (* each fact's final answers *)
(* What a feature may name, and the four kinds of feature by the shape of
   their rules, are in rules/: an extension (its rules name only what it
   owns), a restriction (it only refuses), a relaxation (it answers more
   to questions used only as checks), and alternatives (two owners of one
   question, of which a language takes one). A feature whose rules differ
   from the base's only where one of them refuses changes no answer, only
   whether there is one (rules/Relaxation.v, `common_answers_agree`); the
   boundary is a question whose "no" is an answer, and a kernel that
   follows the way left by whoever searched does not branch on one. *)
(* The rule for a question, chosen by its law, by the kinds of its subject
   and by facts sealed before they can be read (a guard sees only those;
   a rule whose guard is absent falls through to the next by precision). *)
Variable rule : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.

(* What a guard may see: each fact's answer, where it is final. *)
Definition sealed_facts (s : state) (f : nat) : option nat :=
  match find (facts s) f with Some v => if final f v then Some v else None | None => None end.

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

Definition with_place s p := State (facts s) p (scope s) (forces s) (open s) (waiting s).

(* A cell is named by where it was made, by what its kind needs.
   - A place is the steps the rule being run has taken (each cell made and
     each question asked is one), then the places of the asks above it,
     innermost first: the question asked at place `h :: t` runs at
     `0 :: h :: t`, and its asker goes on at `S h :: t`.
   - A name is one per question: named by the questions open above it
     (their keys) and its step in the innermost rule. Two asks of one
     question run the rule again, make the same names and tell the same
     told-once facts of them, which is no conflict. So a name is fixed by
     its question's key: where two occurrences need two names (a site per
     mention), the questions that make them must differ in their keys,
     for instance by the mention each is about. A fact of a name is told
     only with a final value, with no open hole in it: then asking again
     is answering once (`answered_once`, DOnce.v). A rule that tells a
     name a value mentioning a hole of its own run is refused at its
     second ask, which makes another hole.
   - A hole is fresh at every ask: named by its place inside its block's
     question (the steps outside it, where the conductor asked the block,
     follow the order of blocks and are left out). Two asks of one
     question share no hole, so one asker's filling decides nothing of the
     other's (terms/Kept.v, `askers_share_no_hole`).
   No count of the whole run is in a name, so a cell has one name in
   every order of waking and on every thread. A cell an answer made and
   left open is a parameter of the answer when it is kept (`kept`).

   Hole and name differ also in the fact told of the cell when it is made,
   before anything can compare it: a hole's filling is a fact whose every
   answer is final, read only by `Final`, which waits; a name's filling is
   a fact whose join refuses every tell, so two names are told apart at
   once by their names. The scope of a hole and the type of a cell are
   facts the feature tells of it (terms/).

   The engine runs a program only as the rule of a question asked, so
   every cell has a question on its path. A conductor's own program is
   checks of its blocks' questions and makes no cell (conduct/Ends.v,
   `admit`, `block_check_never_refuses`); a cell made with no question open would be named
   alike on two threads (`top_level_cells_alias`). *)
Fixpoint path_code (path : list nat) : nat :=
  match path with [] => 0 | q :: rest => S (Cantor.to_nat (q, path_code rest)) end.
Definition maker (s : state) : list nat := map fst (open s).
(* The block of a path is its outermost question: the one the conductor
   asked for the block. A cell's name holds its block first, so the
   engine reads it at once. *)
Fixpoint outermost (p : list nat) : option nat :=
  match p with [] => None | [h] => Some h | _ :: t => outermost t end.
Definition advance (p : list nat) : list nat := match p with h :: t => S h :: t | [] => [1] end.
Definition here (p : list nat) : nat := match p with h :: _ => h | [] => 0 end.
Definition cell_name (kind : cell_kind) (keys place : list nat) : nat :=
  Cantor.to_nat (code (outermost keys),
    match kind with
    | Name => Cantor.to_nat (0, Cantor.to_nat (path_code keys, here place))
    | Hole => Cantor.to_nat (1, path_code (firstn (length keys) place))
    end).
Definition block_of_name (n : nat) : nat := fst (Cantor.of_nat n).
(* A cell is its block's: a tell of a cell made under another block is a
   conflict, so a block's run changes no other block's cells
   (`blocks_keep_to_themselves`, DCore.v). A named fact is owned or
   shared as its feature declares, checked when a language is built; a
   shared one has a join that never refuses (`never_refuses`). *)
Definition may_tell (s : state) (f : fact) : bool :=
  match f with Named _ => true | Made n => Nat.eqb (block_of_name n) (code (outermost (maker s))) end.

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
  | None => Some (State ((f, v) :: facts s) (place s) (scope s) (forces s) (open s) (waiting s))
  | Some w =>
      match improve f w v with
      | None => None
      | Some u => if Nat.eqb u w then Some s else Some (State ((f, u) :: facts s) (place s) (scope s) (forces s) (open s) (waiting s))
      end
  end.

Fixpoint set_nth {A} (l : list A) (n : nat) (a : A) : list A :=
  match l, n with [] , _ => [] | _ :: rest, 0 => a :: rest | x :: rest, S n => x :: set_nth rest n a end.

Definition with_scope s c := State (facts s) (place s) c (forces s) (open s) (waiting s).

Definition enter (p : put) (s : state) : option state :=
  match p with
  | Bind t => Some (with_scope s (scope s ++ [Binding t None None]))
  | Define t v => Some (with_scope s (scope s ++ [Binding t (Some v) None]))
  | Refine l v =>
      match nth_error (scope s) l with
      | Some (Binding t d None) => Some (with_scope s (set_nth (scope s) l (Binding t d (Some v))))
      | _ => None
      end
  | Context c v => Some (State (facts s) (place s) (scope s) ((c, v) :: forces s) (open s) (waiting s))
  end.

(* At the end of an extent what was in force around comes back. *)
Definition restore (s s1 : state) :=
  State (facts s1) (place s1) (scope s) (forces s) (open s) (waiting s1).

(* Taking back a failed body: the log of facts and the checks kept are
   cut to their marks; cells made stay made. *)
Definition undo (s s1 : state) :=
  State (skipn (length (facts s1) - length (facts s)) (facts s1)) (place s1)
        (scope s1) (forces s1) (open s1) (waiting s).

(* A question's rule starts its steps at the asker's place; the asker
   goes on one step further when the question is answered. *)
Definition opened (q : nat) (a : option nat) (s : state) :=
  State (facts s) (0 :: place s) (scope s) (forces s) ((q, a) :: open s) (waiting s).
Definition closed (s s1 : state) :=
  State (facts s1) (advance (place s)) (scope s) (forces s1) (open s) (waiting s1).
(* After a woken check, the waker goes on where it was. *)
Definition back (s s1 : state) :=
  State (facts s1) (place s) (scope s) (forces s) (open s) (waiting s1).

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
   open, cycles and cells' paths go by the key; the rule and the
   declaration by the kind. *)
Fixpoint view_of (sc : list binding) (uses : list nat) : option (list binding) :=
  match uses with
  | [] => Some []
  | l :: rest => match nth_error sc l, view_of sc rest with Some b, Some v => Some (b :: v) | _, _ => None end
  end.
Definition binding_code (b : binding) : nat := Cantor.to_nat (type_ b, Cantor.to_nat (code (value b), code (known b))).
Definition key_of (q : nat) (view : list binding) : nat := Cantor.to_nat (q, path_code (map binding_code view)).
Definition viewed (s : state) (view : list binding) := State (facts s) (place s) view (forces s) (open s) (waiting s).

Fixpoint remove_one (c : pending) (l : list pending) : list pending :=
  match l with [] => [] | x :: rest => if andb (Nat.eqb (on x) (on c)) (andb (Nat.eqb (of_question x) (of_question c)) (Nat.eqb (told_answer x) (told_answer c))) then rest else x :: remove_one c rest end.

Definition keep (s : state) (c : pending) :=
  State (facts s) (place s) (scope s) (forces s) (open s) (c :: waiting s).

(* An attempt answers for its own work. Its body runs with the checks
   kept before it set aside, so no tell of the body wakes them, and the
   body must settle, whether it answers or refuses: where a check it kept
   still waits, the attempt stops with that wait. So a refusal of that
   check reaches no other block, and no refusal is taken that a check
   given `Ok 0` while it waited could still turn.
   A kept attempt runs those set aside again as it ends; a refused one is
   taken back whole. The checks set aside are held by the attempt, as the
   scope is by a bracket: no count and no slot, so what one feature keeps
   changes nothing another's attempt sees. *)
Definition set_aside (s : state) :=
  State (facts s) (place s) (scope s) (forces s) (open s) [].
Definition rejoined (s s1 : state) :=
  State (facts s1) (place s1) (scope s1) (forces s) (open s1) (waiting s).

(* The checks waiting on a fact, taken out to be run again. *)
Definition woken (s : state) (f : nat) := filter (fun c => Nat.eqb (on c) f) (waiting s).
Definition rest (s : state) (f : nat) :=
  State (facts s) (place s) (scope s) (forces s) (open s)
        (filter (fun c => negb (Nat.eqb (on c) f)) (waiting s)).

(* A kept check is run again in the scope and contexts it was told in. *)
Definition rescope (s : state) (c : pending) :=
  State (facts s) (at_place c) (at_scope c) (at_forces c) (at_open c) (remove_one c (waiting s)).

(* What a run throws away must have settled. A refusal taken back, or a
   round run again, is final only where no check kept by that run still
   waits: such a check gave its rule `Ok 0` while it waited, and could
   still refuse. `kept_inside q o` finds a check kept while `q` was
   answered on top of the questions `o`, at any depth inside it. *)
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
Fixpoint kept_inside (q : nat) (o : list (nat * option nat)) (l : list pending) : option pending :=
  match l with [] => None | c :: l => if inside q o c then Some c else kept_inside q o l end.

(* Waking goes on past a refusal; the tell is refused with the union of
   the data its waking met (each refusal's datum is a set of bits), so no
   refusal it meets is lost. Which tell meets a conflict follows the order
   of waking: of two that conflict, the second is refused. A tell that
   says where it was made beside what it tells makes the refused one name
   both places, the same in every order (boundary/,
   `blame_naming_both_is_order_free`). *)
Definition worse (d : nat) (o : outcome) : outcome :=
  match o with
  | Gives (Ok _) => Gives (Refused d)
  | Gives (Refused e) => Gives (Refused (Nat.lor d e))
  | Stops x => Stops x
  end.

Definition refused (r : result) := match r with Refused _ => true | Ok _ => false end.

(* ------------------------------------------------------- running *)

(* A program run from a state ends with an outcome and a state. A stop
   passes through every continuation, attempt and extent; no rule
   receives it. *)
Inductive run : state -> prog -> outcome -> state -> Prop :=
  | run_ret s r : run s (Ret r) (Gives r) s
  | run_ask s q k r s1 o s2 :
      asked s q (Gives r) s1 -> run s1 (k r) o s2 -> run s (Ask q k) o s2
  | run_ask_stops s q k t s1 : asked s q (Stops t) s1 -> run s (Ask q k) (Stops t) s1
  | run_tell s f v k s1 s2 o s3 :
      may_tell s f = true -> tell_fact s (fact_code f) v = Some s1 ->
      wake s1 (woken s1 (fact_code f)) (Gives (Ok 0)) s2 -> run s2 k o s3 ->
      run s (Tell f v k) o s3
  | run_tell_wakes_refused s f v k s1 d s2 :
      may_tell s f = true -> tell_fact s (fact_code f) v = Some s1 ->
      wake s1 (woken s1 (fact_code f)) (Gives (Refused d)) s2 ->
      run s (Tell f v k) (Stops (Conflict d)) s2
  | run_tell_refused s f v k :
      may_tell s f = true -> tell_fact s (fact_code f) v = None -> run s (Tell f v k) (Stops (Conflict tell_refused)) s
  | run_tell_not_its_block s f v k :
      may_tell s f = false -> run s (Tell f v k) (Stops (Conflict not_its_block)) s
  | run_check s q us a k s1 o s2 :
      checked s q us a (Gives (Ok 0)) s1 -> run s1 k o s2 -> run s (Check q us a k) o s2
  | run_check_refused s q us a k d s1 :
      checked s q us a (Gives (Refused d)) s1 -> run s (Check q us a k) (Stops (Conflict d)) s1
  | run_check_stops s q us a k t s1 : checked s q us a (Stops t) s1 -> run s (Check q us a k) (Stops t) s1
  | run_put s p body k s0 r s1 o s2 :
      enter p s = Some s0 -> run s0 body (Gives r) s1 -> run (restore s s1) (k r) o s2 ->
      run s (Put p body k) o s2
  | run_put_stops s p body k s0 t s1 :
      enter p s = Some s0 -> run s0 body (Stops t) s1 -> run s (Put p body k) (Stops t) (restore s s1)
  | run_put_refused s p body k o s2 :
      enter p s = None -> run s (k (Refused put_refused)) o s2 -> run s (Put p body k) o s2
  | run_attempt_ok s body k v s1 s2 o s3 :
      run (set_aside s) body (Gives (Ok v)) s1 -> waiting s1 = [] -> wake (rejoined s s1) (waiting s) (Gives (Ok 0)) s2 ->
      run s2 (k (Ok v)) o s3 -> run s (Attempt body k) o s3
  (* A check kept outside the attempt that refuses as it ends is a
     conflict of the work around it: the attempt is kept, and the attempt
     around it sees the conflict. *)
  | run_attempt_wakes_conflict s body k v s1 d s2 :
      run (set_aside s) body (Gives (Ok v)) s1 -> waiting s1 = [] -> wake (rejoined s s1) (waiting s) (Gives (Refused d)) s2 ->
      run s (Attempt body k) (Stops (Conflict d)) s2
  | run_attempt_unsettled s body k r s1 c cs :
      run (set_aside s) body (Gives r) s1 -> waiting s1 = c :: cs ->
      run s (Attempt body k) (Stops (Waits (on c))) (undo s (rejoined s s1))
  | run_attempt_refused s body k d s1 o s2 :
      run (set_aside s) body (Gives (Refused d)) s1 -> waiting s1 = [] -> run (undo s (rejoined s s1)) (k (Refused d)) o s2 ->
      run s (Attempt body k) o s2
  | run_attempt_conflict s body k d s1 o s2 :
      run (set_aside s) body (Stops (Conflict d)) s1 -> run (undo s (rejoined s s1)) (k (Refused d)) o s2 ->
      run s (Attempt body k) o s2
  | run_attempt_stops s body k t s1 :
      run (set_aside s) body (Stops t) s1 -> (forall d, t <> Conflict d) ->
      run s (Attempt body k) (Stops t) (undo s (rejoined s s1))

(* Asking: the engine's readings; a question a rule answers, found by
   its rule and passed by what every answer must pass; a question that
   asks itself gets what it assumes, and is found again from what it
   found, joined, until that changes nothing. *)
with asked : state -> question -> outcome -> state -> Prop :=
  | asked_here s q o s1 : reading s q = Some (o, s1) -> asked s q o s1
  | asked_ruled s q us v r s1 :
      view_of (scope s) us = Some v -> find (open s) (key_of q v) = None ->
      rounds (viewed s v) q (assumed (declare q)) (Gives r) s1 ->
      (refused r = true -> kept_inside (key_of q v) (open s) (waiting s1) = None) ->
      asked s (Ruled q us) (Gives (match r with Ok w => if passes (declare q) w then Ok w else Refused not_passed | _ => r end))
        (if refused r then undo s (closed s s1) else closed s s1)
  | asked_ruled_unsettled s q us v d s1 c :
      view_of (scope s) us = Some v -> find (open s) (key_of q v) = None ->
      rounds (viewed s v) q (assumed (declare q)) (Gives (Refused d)) s1 ->
      kept_inside (key_of q v) (open s) (waiting s1) = Some c ->
      asked s (Ruled q us) (Stops (Waits (on c))) (undo s (closed s s1))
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
      run (opened (key_of q (scope s)) a s) (rule (sealed_facts s) q) (Gives r) s1 ->
      (match a, r with Some x, Ok v => join_of (declare q) x v = Some x | _, _ => True end) ->
      rounds s q a (Gives r) s1
  | rounds_again s q x v s1 y o s2 :
      run (opened (key_of q (scope s)) (Some x) s) (rule (sealed_facts s) q) (Gives (Ok v)) s1 ->
      join_of (declare q) x v = Some y -> y <> x -> kept_inside (key_of q (scope s)) (open s) (waiting s1) = None ->
      rounds s q (Some y) o s2 -> rounds s q (Some x) o s2
  | rounds_unsettled s q x v s1 y c :
      run (opened (key_of q (scope s)) (Some x) s) (rule (sealed_facts s) q) (Gives (Ok v)) s1 ->
      join_of (declare q) x v = Some y -> y <> x -> kept_inside (key_of q (scope s)) (open s) (waiting s1) = Some c ->
      rounds s q (Some x) (Stops (Waits (on c))) s1
  | rounds_stops s q a t s1 : run (opened (key_of q (scope s)) a s) (rule (sealed_facts s) q) (Stops t) s1 -> rounds s q a (Stops t) s1

(* A check: the question is asked now; its answer joined with the one
   told must be the one told. Where the question waits, the check is kept
   on what it waits on, and the program goes on. *)
with checked : state -> nat -> list nat -> nat -> outcome -> state -> Prop :=
  | checked_now s q us a b s1 :
      asked s (Ruled q us) (Gives (Ok b)) s1 ->
      checked s q us a (Gives (if (match join_of (declare q) b a with Some c => Nat.eqb c b | None => false end)
                               then Ok 0 else Refused check_failed)) s1
  | checked_refused s q us a d s1 : asked s (Ruled q us) (Gives (Refused d)) s1 -> checked s q us a (Gives (Refused d)) s1
  | checked_kept s q us a f s1 :
      asked s (Ruled q us) (Stops (Waits f)) s1 ->
      checked s q us a (Gives (Ok 0)) (keep (with_place s (advance (place s))) (Pending q a f (scope s) (forces s) (open s) us (place s)))
  | checked_conflict s q us a d s1 :
      asked s (Ruled q us) (Stops (Conflict d)) s1 -> checked s q us a (Gives (Refused d)) s1
  | checked_bounded s q us a s1 : asked s (Ruled q us) (Stops Bounded) s1 -> checked s q us a (Stops Bounded) s1

(* Waking: each check of the list taken out is run again, in its own
   scope and contexts; any order gives the same store
   (`every_order_ends_alike`), also where attempts hold some back
   (`held_back_ends_alike`). The tell is refused with the union of the
   data of the refusals met. *)
with wake : state -> list pending -> outcome -> state -> Prop :=
  | wake_none s : wake s [] (Gives (Ok 0)) s
  | wake_some s c cs s1 o s2 :
      checked (rescope s c) (of_question c) (of_uses c) (told_answer c) (Gives (Ok 0)) s1 ->
      wake (back s s1) cs o s2 -> wake s (c :: cs) o s2
  | wake_refused s c cs d s1 o s2 :
      checked (rescope s c) (of_question c) (of_uses c) (told_answer c) (Gives (Refused d)) s1 ->
      wake (back s s1) cs o s2 -> wake s (c :: cs) (worse d o) s2.

(* ------------------------------------------------- the settled verdict *)

(* What a run says, once what it can decide is decided. A run's answer
   is final only where no check it kept still waits: a kept check gave
   its rule `Ok 0` while it waited and may still refuse. So a run from a
   store with no check kept, ending in outcome `o` and state `s1`, says:
   - `Answered r`: it gave `r` and keeps no check;
   - `Undecided fs`: it stopped on a wait, or ended keeping checks; `fs`
     are the facts they wait on (the fact of the stop first). Telling one
     of them takes the run up again. The kept checks are a set: which of
     them comes first in `fs` follows the order of waking and means
     nothing (`held_back_ends_alike`);
   - `Stopped`: the budget ran out (DBounds.v), never an answer.
   `Undecided` is what a run reports where nothing more is told: the
   checks still kept, each with the fact it waits on. The design leaves
   nothing else to report. *)
Inductive verdict := Answered (r : result) | Undecided (waits_on : list nat) | Stopped.

Definition verdict_of (o : outcome) (s1 : state) : verdict :=
  match o, waiting s1 with
  | Gives r, [] => Answered r
  | Gives _, cs => Undecided (map on cs)
  | Stops (Waits f), cs => Undecided (f :: map on cs)
  | Stops (Conflict d), _ => Answered (Refused d)
  | Stops Bounded, _ => Stopped
  end.

(* The settled verdict of asking `q` on a store with no check kept. *)
Definition settled_verdict (s : state) (q : nat) (v : verdict) : Prop :=
  waiting s = [] /\ exists o s1, run s (Ask (Ruled q []) Ret) o s1 /\ verdict_of o s1 = v.

End Design.

(* ------------------------------------------- what is kept of an answer *)

(* What a read found, by value: never a handle of the run. A variable is
   named by the order the question uses it, not by its level. *)
Inductive read :=
  | ReadAtLeast (f v : nat)
  | ReadFinal (f found : nat)
  | ReadDepth (depth : nat)
  | ReadEntry (used : nat) (b : binding)
  | ReadForce (slot : nat) (found : option nat)
  | ReadCells (count : nat)
  | ReadOpen (q : nat) (found : option (option nat)).

(* The key of a question: its kind, by the name the question declares; its
   canonical form, each variable it mentions numbered in the order it
   first appears; and the types of those variables, in that order. *)
Record key := Key { kind : nat; form : list nat; uses : list (option nat) }.

(* The record of an answer: what it read itself, and for each question it
   asked, that question's key and what it gave: its answer, what it told
   and how many cells it made. It is taken where every read gives what it
   gave and every question asked, found again, gives the same (early
   cutoff). Whether to keep a record is a matter of cost alone.
   An answer that made cells and left them open is kept as a template:
   those cells taken out, how many there are, and what each was told when
   made (its type, over the question's scope and the cells before it).
   Whoever takes it makes that many cells at its own place and gives them
   to the template, which is reading a cell through (terms/Kept.v): every
   take gets fresh cells, and only the first answering keeps the rule's
   own names, so two askers of one key share no hole
   (`askers_share_no_hole`). This rests on a rule seeing a cell's name
   only by identity. *)
Record kept := Kept {
  reads : list read;
  asked_questions : list (key * result * list (nat * nat) * nat);
}.

(* A bound is the budget running out: a stop, made by the engine's count
   of steps, which this relation leaves out (a run with no budget); with
   one, every answer given is the answer without it (DBounds.v). *)
