(* A machine for the design: nothing is run again.

   The surface is Design.v's, unchanged for a rule's author: the five
   verbs (`prog`), the nine questions, the puts and the view, what a
   question declares, each fact's join and final answers, and blocks.
   What changes is how work that cannot go on is kept and taken up. It is
   written as LVars' and concurrent constraint programming's semantics
   are, so that the order theorems are Independence and two steps
   commuting.

   - A task is a program running, with the frames it returns to. A task
     whose read cannot answer has no step: it is blocked, and it steps
     once the store answers it. Nothing is run again but a question's
     rounds, which are its meaning.
   - A check is a task of its own, beside the rule that made it. A check
     of a later stage is an item, chosen later.
   - An attempt opens a group. A group has its own layer of the store:
     what the groups around it hold is read through it, what is told in
     it stays in it. Kept, its layer is joined into the group around;
     failed, it is dropped. So every store only grows.
   - A tell stands on a fact made in the frame (C1): a cell made in it, or,
     in a block's try, the block's facts. Inside an attempt, a tell of the
     block's own fact or of a cell made outside the frame is an ask: it
     steps where the fact holds the value already, fails where the join
     refuses, and is blocked otherwise. Another block's fact has one
     teller: a tell of it fails.
   - A failure is permanent at once and carries nothing: the group is
     dropped with what is inside it, and the attempt gets one fixed
     refusal. What a block's try met goes to a log no step reads. Which
     failure the log holds follows the order the machine runs in, so the
     order theorems are about the verdicts; the log is the same in every
     run because `run` fixes its order.
   - Stability enables the rest. A group is stable where no task inside it
     can step and every blocked task inside it waits on a fact made inside
     it, or on a fact of a block that has left. A stable group chooses its
     least item (the least stage, then the earliest place in the text);
     with none, and nothing open inside it, it is kept where its body
     answered and nothing in it is blocked. A block's try kept is the
     block's leaving: which blocks have left is part of the store, and
     only grows.
   - A trial is an attempt opened by an item, the way a search fills its
     frame's open cells. It runs in a clone of its frame (Oz's search): a
     group inside the frame with copies of the frame's blocked tasks, so
     what it tells wakes the copies, and a copy that fails fails it. Kept,
     the clone takes the frame's place; failed, it is dropped and the
     frame is as it was. Items are chosen one at a time, from a stable
     frame, so nothing else moves meanwhile.
   - Stuck is apart: a stable group that can neither choose nor be kept is
     refused (`refuse_stuck`), and so is a group inside a stable group
     that waits on what only the outer group could have told. This is the
     criterion "nothing waits on what nothing provides", proved apart from
     the order.
   - A cell is named by where it was made (Design.v's `cell_name`), and no
     step does arithmetic on a name: names are compared, never computed
     with. The order theorems are equalities.

   `run` is an evaluator with fuel. At each step it takes the step [pick]
   says among those enabled: any choice is allowed. *)
From Stdlib Require Import List Arith Bool.
Open Scope bool_scope.
From Proof Require Import Design.
Import ListNotations.

(* ------------------------------------------------------------ the parts *)

(* What a task returns to. *)
Inductive frame :=
  (* the asker of a question ([q], whose answers pass) or the outside of a
     put: its scope, contexts, questions open and place *)
  | Back (k : result -> prog) (q : option nat) (sc : list binding) (fo : list (nat * option nat))
         (op : list (nat * option nat)) (pl : list nat)
  (* a question that asks itself: its rule run again from its answer joined *)
  | Rounds (q key x : nat) (op : list (nat * option nat))
  (* where a task ends: a group's body, a check, a block's question *)
  | MainOf (g : nat)
  | CheckOf (q a : nat)
  | BlockOf (b : nat).

Record task := Task {
  prog_of : prog;
  stack : list frame;
  scope_of : list binding;
  forces_of : list (nat * option nat);
  open_of : list (nat * option nat);
  group_of : nat;
  place_of : list nat;
  stage_of : nat;                       (* 0, or the stage of the item it runs *)
}.

Inductive gkind := Root | Try (block : nat) | Frame | Trial.

Record group := Group {
  gid : nat;
  up : nat;                             (* the group around; Root is its own *)
  kind : gkind;
  layer : list (nat * nat);             (* what was told in it, the latest first *)
  made : list nat;                      (* the cells made in it *)
  main : option result;                 (* what its body answered *)
}.

Record machine := Machine {
  tasks : list task;                    (* every task, able to step or blocked *)
  groups : list group;
  awaiting : list (nat * (result -> prog) * task); (* a group, and the attempt waiting for it *)
  items : list (nat * nat * task);      (* a group, a stage, an item *)
  left : list nat;                      (* the blocks that have left *)
  verdicts : list (nat * result);       (* each block's answer *)
  said : list (nat * (nat * nat));      (* the log: what a block's try met; no step reads it *)
  next : nat;                           (* groups opened so far *)
  steps : nat;
}.

Section Machine.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

(* The one refusal a failed or stuck group gives. *)
Definition taken_back := conflicted.

(* ------------------------------------------------------------ groups *)

Definition find_group (m : machine) (g : nat) : option group := List.find (fun h => Nat.eqb (gid h) g) (groups m).
Definition up_of (m : machine) (g : nat) : nat := match find_group m g with Some h => up h | None => 0 end.
Definition kind_of (m : machine) (g : nat) : gkind := match find_group m g with Some h => kind h | None => Root end.

(* [g] and every group around it, innermost first. *)
Fixpoint climb (fuel : nat) (m : machine) (g : nat) : list nat :=
  match fuel with
  | 0 => [g]
  | S n => if Nat.eqb (up_of m g) g then [g] else g :: climb n m (up_of m g)
  end.
Definition chain (m : machine) (g : nat) := climb (length (groups m)) m g.
Definition within (m : machine) (g a : nat) : bool := existsb (Nat.eqb a) (chain m g).
Definition depth_of (m : machine) (g : nat) := length (chain m g).

(* The frame a tell is judged by: the nearest group that is not a trial;
   and the groups from [g] out to it. *)
Definition is_trial (m : machine) (g : nat) := match kind_of m g with Trial => true | _ => false end.
Definition frame_of (m : machine) (g : nat) : nat := hd g (filter (fun h => negb (is_trial m h)) (chain m g)).
Fixpoint upto_frame (m : machine) (l : list nat) : list nat :=
  match l with [] => [] | h :: rest => if is_trial m h then h :: upto_frame m rest else [h] end.
Definition to_frame (m : machine) (g : nat) : list nat := upto_frame m (chain m g).

(* The block a task works for: its outermost question. *)
Definition block_of (t : task) : nat := match outermost (map fst (open_of t)) with Some b => b | None => 0 end.

(* ------------------------------------------------------------ the store *)

(* A fact as [g] sees it: the innermost layer that holds it. *)
Definition layer_of (m : machine) (g : nat) := match find_group m g with Some h => layer h | None => [] end.
Fixpoint first_held (ls : list (list (nat * nat))) (f : nat) : option nat :=
  match ls with [] => None | l :: rest => match find l f with Some v => Some v | None => first_held rest f end end.
Definition held (m : machine) (g f : nat) : option nat := first_held (map (layer_of m) (chain m g)) f.

(* A block's fact is seen by its own block, and by the others once it has
   left. *)
Definition seen (m : machine) (t : task) (f : nat) : option nat :=
  match fact_of_code f with
  | Owned b _ => if Nat.eqb b (block_of t) || existsb (Nat.eqb b) (left m) then held m (group_of t) f else None
  | Made _ => held m (group_of t) f
  end.

Definition made_of (m : machine) (g : nat) := match find_group m g with Some h => made h | None => [] end.

(* Made in the frame of [g]: a cell made there or in a trial of it, or, in
   a block's try, the block's facts. *)
Definition made_here (m : machine) (g f : nat) : bool :=
  match fact_of_code f with
  | Owned b _ => match kind_of m (frame_of m g) with Try b' => Nat.eqb b b' | _ => false end
  | Made c => existsb (fun h => existsb (Nat.eqb c) (made_of m h)) (to_frame m g)
  end.

(* Made anywhere inside [g]. *)
Definition made_inside (m : machine) (g f : nat) : bool :=
  match fact_of_code f with
  | Owned b _ => existsb (fun h => match kind h with Try b' => Nat.eqb b b' && within m (gid h) g | _ => false end) (groups m)
  | Made c => existsb (fun h => within m (gid h) g && existsb (Nat.eqb c) (made h)) (groups m)
  end.

(* ------------------------------------------------------------ editing the machine *)

Definition with_tasks m ts := Machine ts (groups m) (awaiting m) (items m) (left m) (verdicts m) (said m) (next m) (steps m).
Definition set_group (m : machine) (h : group) :=
  Machine (tasks m) (map (fun x => if Nat.eqb (gid x) (gid h) then h else x) (groups m)) (awaiting m) (items m)
          (left m) (verdicts m) (said m) (next m) (steps m).
Definition goes_on (t : task) (p : prog) :=
  Task p (stack t) (scope_of t) (forces_of t) (open_of t) (group_of t) (advance (place_of t)) (stage_of t).
Definition moved (t : task) (g : nat) :=
  Task (prog_of t) (stack t) (scope_of t) (forces_of t) (open_of t) g (place_of t) (stage_of t).
(* A task is known by its position in the list of tasks; [i]'s replaced
   by [ts]. *)
Definition without {A} (i : nat) (l : list A) := firstn i l ++ skipn (S i) l.
Definition replace (m : machine) (i : nat) (ts : list task) := with_tasks m (ts ++ without i (tasks m)).

Definition tell_in (m : machine) (g f v : nat) :=
  match find_group m g with
  | Some h => set_group m (Group (gid h) (up h) (kind h) ((f, v) :: layer h) (made h) (main h))
  | None => m
  end.

(* ------------------------------------------------------------ a group ends *)

Definition inside (m : machine) (g : nat) := filter (fun h => within m (gid h) g) (groups m).

(* The attempt that waits for [g] goes on with [r]. *)
Definition resume (m : machine) (g : nat) (r : result) :=
  match List.find (fun e => Nat.eqb (fst (fst e)) g) (awaiting m) with
  | Some (_, k, t) =>
      Machine (goes_on t (k r) :: tasks m) (groups m) (filter (fun e => negb (Nat.eqb (fst (fst e)) g)) (awaiting m))
              (items m) (left m) (verdicts m) (said m) (next m) (steps m)
  | None => m
  end.

(* A group fails, or is refused as stuck: it is dropped with what is
   inside it, and the attempt gets the fixed refusal. A block's try that
   fails has left, with nothing told. *)
Definition drop (m : machine) (g : nat) (why : option (nat * nat)) :=
  let gone h := existsb (fun x => Nat.eqb (gid x) h) (inside m g) in
  let m1 := Machine (filter (fun t => negb (gone (group_of t))) (tasks m))
                    (filter (fun x => negb (gone (gid x))) (groups m))
                    (filter (fun e => Nat.eqb (fst (fst e)) g || negb (gone (group_of (snd e)))) (awaiting m))
                    (filter (fun e => negb (gone (fst (fst e)))) (items m))
                    (match kind_of m g with Try b => b :: left m | _ => left m end)
                    (verdicts m)
                    (match kind_of m g, why with Try b, Some w => (b, w) :: said m | _, _ => said m end)
                    (next m) (steps m) in
  resume m1 g (Refused taken_back).

(* A group kept: its layer is joined into the group around, its cells
   too. A trial kept takes its frame's place: the frame's own tasks are
   those left in the trial. A block's try kept has left. *)
Definition keep (m : machine) (g : nat) (v : nat) :=
  let u := up_of m g in
  let mine := match find_group m g with Some h => h | None => Group g u Frame [] [] None end in
  let m1 := match find_group m u with
            | Some h => set_group m (Group (gid h) (up h) (kind h) (layer mine ++ layer h) (made mine ++ made h) (main h))
            | None => m end in
  let ts := match kind mine with
            | Trial => map (fun t => if Nat.eqb (group_of t) g then moved t u else t)
                           (filter (fun t => negb (Nat.eqb (group_of t) u)) (tasks m1))
            | _ => tasks m1 end in
  let m2 := Machine ts (filter (fun h => negb (Nat.eqb (gid h) g)) (groups m1)) (awaiting m1) (items m1)
                    (match kind mine with Try b => b :: left m1 | _ => left m1 end) (verdicts m1) (said m1) (next m1) (steps m1) in
  resume m2 g (Ok v).

(* ------------------------------------------------------------ the step of a task *)

Definition passed (q : nat) (r : result) :=
  match r with Ok w => if passes (declare q) w then Ok w else Refused not_passed | _ => r end.

(* A task entering a question's rule, on its view, under it, with the
   asker's frame to return to; or answered at once, where the question
   has no view, or asks itself. *)
Definition entered (t : task) (q : nat) (us : list nat) (k : result -> prog) : task :=
  match view_of (scope_of t) us with
  | None => goes_on t (k (Refused no_entry))
  | Some v =>
      let key := key_of q v in
      match find (open_of t) key with
      | Some (Some a) => goes_on t (k (Ok a))
      | Some None => goes_on t (k (Refused asks_itself))
      | None =>
          let backs := Back k (Some q) (scope_of t) (forces_of t) (open_of t) (place_of t) :: stack t in
          let stack' := match assumed (declare q) with Some x => Rounds q key x (open_of t) :: backs | None => backs end in
          Task (rule q) stack' v (forces_of t) ((key, assumed (declare q)) :: open_of t) (group_of t) (0 :: place_of t) (stage_of t)
      end
  end.

(* A task returns [r] to its top frame. *)
Definition back_to (m : machine) (i : nat) (t : task) (r : result) : machine :=
  match stack t with
  | [] => replace m i []
  | Back k q sc fo op pl :: rest =>
      replace m i [Task (k (match q with Some q => passed q r | None => r end)) rest sc fo op (group_of t) (advance pl) (stage_of t)]
  | Rounds q key x op :: rest =>
      let ret r := Task (Ret r) rest (scope_of t) (forces_of t) (open_of t) (group_of t) (place_of t) (stage_of t) in
      match r with
      | Ok v =>
          match join_of (declare q) x v with
          | Some y => if Nat.eqb y x then replace m i [ret (Ok v)]
                      else replace m i [Task (rule q) (Rounds q key y op :: rest) (scope_of t) (forces_of t)
                                             ((key, Some y) :: op) (group_of t) (place_of t) (stage_of t)]
          | None => replace m i [ret (Refused asks_itself)]
          end
      | Refused d => replace m i [ret (Refused d)]
      end
  | MainOf g :: _ =>
      match r, find_group m g with
      | Ok _, Some h => set_group (replace m i []) (Group (gid h) (up h) (kind h) (layer h) (made h) (Some r))
      | _, _ => drop (replace m i []) g None
      end
  | CheckOf q a :: _ => if agrees declare q a r then replace m i [] else drop m (group_of t) (Some (q, a))
  | BlockOf b :: _ =>
      let m1 := replace m i [] in
      Machine (tasks m1) (groups m1) (awaiting m1) (items m1) (left m1) ((b, r) :: verdicts m1) (said m1) (next m1) (steps m1)
  end.

Definition holds_no_hole (f : fact) (v : nat) : bool :=
  match f with Owned _ _ => negb (existsb is_hole (cells_of v)) | Made _ => true end.

Definition reading (t : task) (q : question) : result :=
  match q with
  | Depth => Ok (length (scope_of t))
  | TypeAt l => match nth_error (scope_of t) l with Some b => Ok (type_ b) | None => Refused no_entry end
  | ValueAt l => match nth_error (scope_of t) l with Some b => Ok (code (value b)) | None => Refused no_entry end
  | KnownAt l => match nth_error (scope_of t) l with Some b => Ok (code (known b)) | None => Refused no_entry end
  | InForce c => Ok (match find (forces_of t) c with Some o => code o | None => 0 end)
  | _ => Refused no_entry
  end.

Definition entered_put (t : task) (p : put) : option (list binding * list (nat * option nat)) :=
  let sc := scope_of t in
  match p with
  | Bind ty => Some (sc ++ [Binding ty None None], forces_of t)
  | Define ty v => Some (sc ++ [Binding ty (Some v) None], forces_of t)
  | Refine l v => match nth_error sc l with
                  | Some (Binding ty d None) => Some (set_nth sc l (Binding ty d (Some v)), forces_of t)
                  | _ => None end
  | Context c v => Some (sc, (c, v) :: forces_of t)
  end.

(* One step of a task; None where it is blocked. *)
Definition step_task (m : machine) (i : nat) (t : task) : option machine :=
  let g := group_of t in
  match prog_of t with
  | Ret r => Some (back_to m i t r)
  | Ask (AtLeast f v) k =>
      match seen m t (fact_code f) with
      | Some w => if at_least improve (fact_code f) v w then Some (replace m i [goes_on t (k (Ok 0))]) else None
      | None => None
      end
  | Ask (Final f) k =>
      match seen m t (fact_code f) with
      | Some w => if final (fact_code f) w then Some (replace m i [goes_on t (k (Ok w))]) else None
      | None => None
      end
  | Ask (Ruled q us) k =>
      Some (replace m i [if Nat.ltb 0 (stage (declare q)) then goes_on t (k (Refused not_yet)) else entered t q us k])
  | Ask (NewCell kd) k =>
      let n := cell_name kd (map fst (open_of t)) (place_of t) in
      let m1 := match find_group m g with
                | Some h => set_group m (Group (gid h) (up h) (kind h) (layer h) (n :: made h) (main h))
                | None => m end in
      Some (replace m1 i [goes_on t (k (Ok n))])
  | Ask q k => Some (replace m i [goes_on t (k (reading t q))])
  | Tell f v k =>
      let c := fact_code f in
      let fails := Some (drop m g (Some (c, v))) in
      if negb (holds_no_hole f v) then fails
      else if made_here m g c then
        match held m g c with
        | None => Some (replace (tell_in m g c v) i [goes_on t k])
        | Some w => match improve c w v with
                    | None => fails
                    | Some u => Some (replace (if Nat.eqb u w then m else tell_in m g c u) i [goes_on t k])
                    end
        end
      else
        (* made outside the frame: another block's fact fails; the block's
           own fact or a cell, inside an attempt, is asked *)
        let own := match f with Owned b _ => Nat.eqb b (block_of t) | Made _ => true end in
        if negb own || Nat.eqb (frame_of m g) 0 then fails
        else match held m g c with
             | Some w => match improve c w v with
                         | None => fails
                         | Some u => if Nat.eqb u w then Some (replace m i [goes_on t k]) else None
                         end
             | None => None
             end
  | Check q us a k =>
      (* a check asks its question whatever its stage; one of a later stage
         is an item *)
      let item := entered (Task (Ret (Ok 0)) [CheckOf q a] (scope_of t) (forces_of t) (open_of t) g (place_of t)
                                (stage (declare q))) q us (fun r => Ret r) in
      if Nat.eqb (stage (declare q)) 0 then Some (replace m i [goes_on t k; item])
      else let m1 := replace m i [goes_on t k] in
           Some (Machine (tasks m1) (groups m1) (awaiting m1) ((g, stage (declare q), item) :: items m1)
                         (left m1) (verdicts m1) (said m1) (next m1) (steps m1))
  | Put p body k =>
      match entered_put t p with
      | None => Some (replace m i [goes_on t (k (Refused put_refused))])
      | Some (sc', fo') =>
          Some (replace m i [Task body (Back k None (scope_of t) (forces_of t) (open_of t) (place_of t) :: stack t)
                                  sc' fo' (open_of t) g (place_of t) (stage_of t)])
      end
  | Attempt body k =>
      let n := next m in
      let at_ := advance (place_of t) in
      let try_ := Nat.eqb g 0 && Nat.eqb (length (open_of t)) 1 && Nat.eqb (here (place_of t)) 0 in
      let trial := Nat.ltb 0 (stage_of t) in
      let kd := if trial then Trial else if try_ then Try (block_of t) else Frame in
      let body_task := Task body [MainOf n] (scope_of t) (forces_of t) (open_of t) n (0 :: at_) (stage_of t) in
      (* a trial copies its frame's blocked tasks, so what it tells wakes them *)
      let others := without i (tasks m) in
      let copies := if trial then map (fun u => moved u n) (filter (fun u => Nat.eqb (group_of u) g) others) else [] in
      let waiting := Task (prog_of t) (stack t) (scope_of t) (forces_of t) (open_of t) g at_ (stage_of t) in
      Some (Machine (body_task :: copies ++ others)
                    (Group n g kd [] [] None :: groups m) ((n, k, waiting) :: awaiting m) (items m) (left m) (verdicts m)
                    (said m) (S n) (steps m))
  end.

(* ------------------------------------------------------------ stability *)

(* What a blocked task waits on. *)
Definition waits_on (t : task) : nat :=
  match prog_of t with Ask (AtLeast f _) _ | Ask (Final f) _ => fact_code f | Tell f _ _ => fact_code f | _ => 0 end.
Definition can_step (m : machine) (i : nat) (t : task) : bool := match step_task m i t with Some _ => true | None => false end.
Definition indexed {A} (l : list A) := combine (seq 0 (length l)) l.
Definition has_left (m : machine) (f : nat) : bool :=
  match fact_of_code f with Owned b _ => existsb (Nat.eqb b) (left m) | Made _ => false end.

(* Nothing inside [g] can step, and every task blocked inside it waits on
   a fact made inside it, or on a fact of a block that has left. *)
Definition stable (m : machine) (g : nat) : bool :=
  forallb (fun e => let '(i, t) := e in
                    negb (within m (group_of t) g) ||
                    (negb (can_step m i t) && (made_inside m g (waits_on t) || has_left m (waits_on t))))
          (indexed (tasks m)).

Fixpoint earlier_place (p p' : list nat) : bool :=
  match p, p' with
  | [], _ :: _ => true
  | h :: t, h' :: t' => Nat.ltb h h' || (Nat.eqb h h' && earlier_place t t')
  | _, _ => false
  end.
Definition before_item (a b : nat * nat * task) :=
  let '(_, s, t) := a in let '(_, s', t') := b in
  Nat.ltb s s' || (Nat.eqb s s' && earlier_place (rev (place_of t)) (rev (place_of t'))).
Definition least {A} (lt : A -> A -> bool) (l : list A) : option A :=
  fold_left (fun acc x => match acc with Some y => if lt x y then Some x else acc | None => Some x end) l None.
(* The position of the least, by [lt]. *)
Definition least_at {A} (lt : A -> A -> bool) (l : list A) : option nat :=
  option_map fst (least (fun a b => lt (snd a) (snd b)) (indexed l)).

Definition blocked_inside (m : machine) (g : nat) := existsb (fun t => within m (group_of t) g) (tasks m).
Definition open_inside (m : machine) (g : nat) := filter (fun h => negb (Nat.eqb (gid h) g) && within m (gid h) g) (groups m).
Definition items_of (m : machine) (g : nat) := filter (fun e => Nat.eqb (fst (fst e)) g) (items m).
Definition item_ok (g : nat) (e : nat * nat * task) := Nat.eqb (fst (fst e)) g.

(* With no item: kept where its body answered and nothing is open or
   blocked inside it. *)
Definition no_item (m : machine) (g : nat) : option machine :=
  match find_group m g with
  | Some h => match main h, open_inside m g, blocked_inside m g with
              | Some (Ok v), [], false => Some (keep m g v)
              | _, _, _ => None
              end
  | None => None
  end.

(* A stable group chooses its least item, or, with none and nothing open
   or blocked inside it, is kept where its body answered. *)
Definition choose_or_keep (m : machine) (g : nat) : option machine :=
  if negb (stable m g) then None else
  match least_at (fun a b => item_ok g a && (negb (item_ok g b) || before_item a b)) (items m) with
  | Some j =>
      match nth_error (items m) j with
      | Some (h, _, item) =>
          if Nat.eqb h g then
            Some (Machine (item :: tasks m) (groups m) (awaiting m) (without j (items m)) (left m) (verdicts m) (said m) (next m) (steps m))
          else no_item m g
      | None => no_item m g
      end
  | None => no_item m g
  end.

(* Stuck, apart from the order: a stable group with no item that cannot be
   kept is refused, the innermost group open inside it first, since only
   the outer group could have told what that waits on. *)
Definition refuse_stuck (m : machine) (g : nat) : option machine :=
  if negb (stable m g) || negb (Nat.eqb (length (items_of m g)) 0) then None else
  match least (fun a b => Nat.ltb (depth_of m (gid b)) (depth_of m (gid a))) (open_inside m g) with
  | Some c => Some (drop m (gid c) None)
  | None => match find_group m g with
            | Some h => match main h, blocked_inside m g with
                        | Some (Ok _), false => None
                        | _, _ => Some (drop m g None)
                        end
            | None => None
            end
  end.

(* ------------------------------------------------------------ running *)

(* Every step enabled: each task that can step, then each group that can
   choose or be kept, then each that is stuck. *)
Definition enabled (m : machine) : list machine :=
  let others := filter (fun h => negb (Nat.eqb (gid h) 0)) (groups m) in
  flat_map (fun e => match step_task m (fst e) (snd e) with Some m' => [m'] | None => [] end) (indexed (tasks m)) ++
  flat_map (fun h => match choose_or_keep m (gid h) with Some m' => [m'] | None => [] end) others ++
  flat_map (fun h => match refuse_stuck m (gid h) with Some m' => [m'] | None => [] end) others.

Definition tick (m : machine) := Machine (tasks m) (groups m) (awaiting m) (items m) (left m) (verdicts m) (said m) (next m) (S (steps m)).

(* Take the step [pick] says, of those enabled. *)
Fixpoint run (fuel : nat) (pick : nat -> nat) (m : machine) : machine :=
  match fuel with
  | 0 => m
  | S n =>
      let es := enabled m in
      match es with
      | [] => m
      | m0 :: _ => run n pick (tick (match nth_error es (pick (length es)) with Some m' => m' | None => m0 end))
      end
  end.

(* The conductor: each block's question asked, as a task of Root, in the
   order given. Root's layer holds what is given at the start, and [gone]
   the blocks given as having left. *)
Definition conductor (blocks : list nat) (given : list (nat * nat)) (gone : list nat) : machine :=
  Machine (map (fun e => Task (Ask (Ruled (snd e) []) (fun r => Ret r)) [BlockOf (snd e)] [] [] [] 0 [fst e] 0)
               (combine (seq 0 (length blocks)) blocks))
          [Group 0 0 Root given [] None] [] [] gone [] [] 1 0.

End Machine.
