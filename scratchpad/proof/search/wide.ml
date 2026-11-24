(* The design (A, Design.v's evaluator) against the machine (M,
   ../Machine.v's), over the wider alphabet of lang.ml: scope and puts,
   a question that asks itself, every contribution joined, a second kind
   of join, refusals that carry data, trials inside trials. The machine is
   run in every order of its steps: each state reached is kept by a
   fingerprint, so an order that meets a state already seen stops there.

   ./wide SWEEP [count]                      every system of a sweep (below)
   ./wide named                              the programs written by hand
       below, on A and on M in every order
   ./wide holes                              the programs of the holes'
       store, by hand and DRAWS at random, on M in every order
   ./wide random                             the random search of the quick
       check alone, SEED and DRAWS *)
open Engine
open Lang
open Designs

(* ------------------------------------------------------------ the language *)

(* A block's fact 0 joins by the greatest, final at 2; its fact 1 by the
   union of bits, final at 3; a cell is told once. *)
(* Where a run joins two codes of the Cantor table by their order, or a
   code by its bits, its ending follows the order the table gave out its
   codes, which another engine cannot know: the corpus leaves such a
   system out (`dump`). *)
let by_codes = ref false
let note_codes ~bits a b =
  let big v = v >= Codes.offset in
  if a <> b && ((big a && big b) || (bits && (big a || big b) && a <> 0 && b <> 0)) then by_codes := true
let improve f a b = match fact_of_code f with
  | Owned (_, 1) -> note_codes ~bits:true a b; Some (a lor b)
  | Owned _ -> note_codes ~bits:false a b; Some (max a b)
  | Made _ -> if a = b then Some a else None
let final f v = match fact_of_code f with Owned (_, 1) -> v = 3 | Owned _ -> v >= 2 | Made _ -> true
let decl ?assumed ?(law = One) stage = { law_of = law; join_of = (fun a b -> note_codes ~bits:false a b; Some (max a b)); passes = (fun _ -> true); assumed; stage }
(* 0 propagates; 1 and 4 are of stage 1; 2 asks itself, assuming 0; 3 is
   every contribution of 0 and 2, joined; 5 propagates, and its answers
   join only where equal. The programs of the holes' store ask 25, 26 and
   40 to 49, which ask themselves, assuming 0, 30 and 50 to 57, of stage
   1, and 58 and 59, of stage 2. *)
let declare k = match k with
  | 1 | 4 | 30 -> decl 1 | 2 | 25 | 26 -> decl ~assumed:0 0 | 3 -> decl ~law:Every 0
  | k when k >= 40 && k < 50 -> decl ~assumed:0 0
  | 58 | 59 -> decl 2
  | k when k >= 50 && k < 60 -> decl 1
  | 5 -> { (decl 0) with join_of = (fun a b -> if a = b then Some a else None) }
  | _ -> decl 0
(* A contribution's question is checked with the join's unit first, then
   each is asked and the answers joined, a refusal over the answers. *)
let every =
  Check (0, [], 0, Check (2, [], 0, Ask (Ruled (0, []), fun r0 -> Ask (Ruled (2, []), fun r2 ->
    match r0, r2 with Ok a, Ok b -> Ret (Ok (max a b)) | Refused d, _ | _, Refused d -> Ret (Refused d)))))
type system = (int * p) list
(* A system whose question 99 is `Refused` runs its blocks bare: a
   block's rule is its work, with no try around it. *)
let bare = 99
let rule_of (sys : system) k = match List.assoc_opt k sys with
  | Some w when is_block k && List.assoc_opt bare sys = Some (PRet None) -> prog [] w
  | Some w when is_block k -> Attempt (prog [] w, fun r -> match r with Ok v -> Ret (Ok (v + 1)) | Refused _ -> Ret (Ok 0))
  | Some w -> prog [] w
  | None -> if k = 3 then every else Ret (Ok 0)
let lang sys = { improve; final; whole = (fun _ -> None); rule = rule_of sys; declare }

type said = Answer of int | Refusal | Open
let show_said = function Answer v -> Printf.sprintf "answer %d" v | Refusal -> "refused" | Open -> "undecided"
let show_fact f = match fact_of_code f with
  | Owned (b, n) -> if b = block_key 0 then Printf.sprintf "own0.%d" n else if b = block_key 1 then Printf.sprintf "own1.%d" n else "own?"
  | Made n -> Printf.sprintf "cell%d" n
let show_facts fs = "{" ^ String.concat ", " (List.map (fun (f, v) -> show_fact f ^ "=" ^ string_of_int v) fs) ^ "}"
let show_sys sys = String.concat "; " (List.map (fun (k, w) -> Printf.sprintf "%s := %s"
    (if k = 99 then "bare" else if is_block k then Printf.sprintf "block%d" (k - 10) else Printf.sprintf "q%d" k) (show w)) sys)

(* How a run ended: each block's verdict, the blocks' facts, and the log. *)
type ending = { verdicts : (int * said) list; owned : (int * int) list; waited : string list; clashes : string list;
                fault : bool; classes : string list;
                (* the classes as a reader reads them (`classes_read`): what
                   every order must end with alike *)
                read_classes : string list }
(* A run that ended at a fault of the rules: a write moved a fact a group
   froze (Machine.v, `faulted`). *)
let is_faulted (m : machine) = List.exists (fun (_, w) -> match w with FedBack _ | Twice _ -> true | _ -> false) m.said
let show_ending e =
  if e.fault then "fault of the rules" else
  Printf.sprintf "%s; facts %s%s%s" (String.concat ", " (List.map (fun (b, v) -> Printf.sprintf "block%d %s" b (show_said v)) e.verdicts))
    (show_facts e.owned)
    (if e.waited = [] then "" else "; waited " ^ String.concat ", " e.waited)
    (if e.clashes = [] then "" else "; met " ^ String.concat ", " e.clashes)

(* ------------------------------------------------------------ A *)

let conduct_order order = List.fold_right (fun b k -> Check (block_kind b, [], 0, k)) order (Ret (Ok 0))
let run_a sys blocks order start : ending option =
  let l = lang sys in
  let s0 = { at_start with facts = start } in
  match Engine.go improve final cells_of l.rule declare false 300 (TRun (conduct_order order)) s0 with
  | None | Some (Stops Bounded, _) -> None
  | Some (_, e) ->
      let verdict b =
        if List.exists (fun c -> c.of_question = block_kind b) e.waiting then Open
        (* the block's question, asked against what the others told: not
           against its own work, which asking again would do twice *)
        else let others = List.filter (fun (f, _) -> match fact_of_code f with
                                          | Owned (k, _) -> k <> block_key b | Made _ -> false) e.facts in
        match Engine.go improve final cells_of l.rule declare false 300 (TRun (Ask (Ruled (block_kind b, []), fun r -> Ret r)))
                { at_start with facts = start @ others } with
          (* as Design.v's verdict_of: an answer with a check still kept is
             undecided *)
          | Some (Gives _, s') when s'.waiting <> [] -> Open
          | Some (Gives (Ok v), _) -> if v >= 1 then Answer (v - 1) else Refusal
          | Some (Gives (Refused _), _) -> Refusal
          (* a conflict stops the block, which ends refused *)
          | Some (Stops (Conflict _), _) -> Refusal
          | _ -> Open in
      Some { verdicts = List.map (fun b -> (b, verdict b)) blocks; owned = owned_only e.facts; waited = []; clashes = []; fault = false; classes = []; read_classes = [] }

(* ------------------------------------------------------------ M, every order *)

(* Each hole Root holds at the end, with its class: the values the
   equations posted there hold equal to the one it leads to, each as
   told, or that it leads to none, with the holes that lead to the same
   hole as it. Which of those is bound to which follows the order the
   groups made them in, and is no part of what the store means. A class
   holds each value as told, so a value told again in another
   representation is counted: what a program that counts a class reads
   (`Classes`). *)
let hole_classes (m : machine) =
  let s = Engine.store_at m [] and eqs = Engine.equations_of m [] in
  let holes = List.sort_uniq compare (Engine.made_of m []) in
  let root x = match Engine.resolve shape_of s (Of_hole x) with At_hole c -> Some c | At_term _ -> None in
  List.map (fun x ->
      let values = match Engine.resolve shape_of s (Of_hole x) with
        | At_hole c -> [ "open " ^ String.concat " " (List.sort compare (List.filter_map (fun y ->
              if root y = Some c then Some ("?" ^ content y) else None) holes)) ]
        (* the values told, the engine's imitation left out: a program
           counts a class by what it told (I1, I2) *)
        | At_term (w, _, _) -> List.sort_uniq compare (List.map content (List.filter (fun v -> not (Engine.imitation_of shape_of v))
                                                                            (Engine.equal_through (List.length eqs + 1) eqs [ w ]))) in
      content x ^ " = {" ^ String.concat ", " values ^ "}")
    holes
(* The same classes as a reader reads them: each value through its holes,
   a hole in it standing for its own class read so, never for the value it
   is bound to. Two machines alike end with the same classes so read:
   which of two holes is bound to which, and whether a class holds a value
   again in another representation (List(?d) beside List(3), ?d being 3),
   follow the order things were told in, and no reader but one of a hole
   as it is, or of every value of a class, sees them. So do which parts
   the engine made: a hole told before it met another class has its own
   imitation, one told after leads to the other's. A class is listed by
   the holes the program made, each part read through its imitation, and
   a hole in its own class stands for nothing more. *)
let classes_read (m : machine) =
  let s = Engine.store_at m [] and eqs = Engine.equations_of m [] in
  let holes = List.filter (fun x -> Engine.part_hole_of x = None) (List.sort_uniq compare (Engine.made_of m [])) in
  let root x = match Engine.resolve shape_of s (Of_hole x) with At_hole c -> Some c | At_term _ -> None in
  let rec class_of fuel x = match Engine.resolve shape_of s (Of_hole x) with
    | At_hole c -> "open " ^ String.concat " " (List.sort compare (List.filter_map (fun y ->
        if root y = Some c then Some ("?" ^ content y) else None) holes))
    | At_term (w, _, _) ->
        "{" ^ String.concat ", " (List.sort_uniq compare (List.map (through fuel)
                                                            (List.filter (fun v -> match shape_of v with Refers _ -> false | _ -> true)
                                                               (Engine.equal_through (List.length eqs + 1) eqs [ w ])))) ^ "}"
  and through fuel v =
    if fuel = 0 then content v
    else match shape_of v with
      | Refers c -> class_of (fuel - 1) c
      | Rigid (h, args) when args <> [] && v >= Codes.term_base ->
          Printf.sprintf "(term %d%s)" h (String.concat "" (List.map (fun a -> " " ^ through (fuel - 1) a) args))
      | _ -> content v in
  List.map (fun x -> content x ^ " = " ^ class_of 6 x) holes
let ending_of blocks (m : machine) =
  let block_of_key k = List.find_opt (fun b -> block_key b = k) blocks in
  let log f = List.sort compare (List.filter_map (fun (k, w) -> match block_of_key k, f w with
      | Some b, Some s -> Some (Printf.sprintf "block%d %s" b s) | _ -> None) m.said) in
  { verdicts = List.map (fun b -> (b, match List.assoc_opt (block_kind b) m.verdicts with
                                   | Some (Ok v) -> if v >= 1 then Answer (v - 1) else Refusal
                                   | Some (Refused _) -> Refusal | None -> Open)) blocks;
    owned = owned_only (match List.find_opt (fun g -> g.gid = []) m.groups with Some g -> g.layer | None -> []);
    waited = log (function Waited f -> Some (show_fact f) | _ -> None);
    clashes = log (function Clash (f, v) -> Some (Printf.sprintf "clash %s %d" (show_fact f) v)
                          | Unmet (q, a) -> Some (Printf.sprintf "check q%d %d" q a) | Gave d -> Some (Printf.sprintf "gave %d" d)
                          | Unequal (a, b) -> Some (Printf.sprintf "unequal %d %d" a b) | Cycle (x, v) -> Some (Printf.sprintf "cycle ?%d %d" x v)
                          | Untaken (h, v) -> Some (Printf.sprintf "untaken %d %d" h v)
                          | Waited _ | FedBack _ | Twice _ -> None);
    fault = is_faulted m; classes = hole_classes m; read_classes = classes_read m }

(* A state's fingerprint: its parts as bytes, closures with what they
   hold, each list sorted, each layer read as the latest value of each
   fact a block owns and its equations in the order it holds them. The
   search merges two machines only where they share it: where the order
   theorems say they step alike (rules/Independence.v, `alike`), lists as
   multisets and an owned fact by its latest value. Of the equations no
   such theorem is proved, so their order is kept. `FINGERPRINT=exact`
   merges only machines equal as data.

   With [alike], a layer's equations are read as a multiset: what the
   order proofs over the holes' store are to show is alike. Local confluence meets up to it, and every two
   machines reached that are alike so but not the same must step to
   alike machines (`alike_steps`). *)
(* A task that takes an equation apart (Machine.v, `equating`). *)
let equating (t : task0) = match t.stack with [ EquateOf _ ] -> true | _ -> false
(* What a group's store means: the bindings of the layers of its chain and
   the tells the tasks there still have to make, solved by first-order
   unification, each hole named by its class's least hole and read in
   full; or None, where they clash or hold a cycle, or a task there
   refuses. Two machines that differ only in which of two equivalent
   bindings a layer holds, or in what a task has told yet, mean the same. *)
let meaning (m : machine) g =
  let chain = Engine.chain m g in
  (* a hole the task has still to make is the one its run names at its
     place *)
  let rec tells (t : task0) place acc = function
    | Ret (Ok _) -> Some acc | Tell (Made x, v, k) -> tells t place ((x, v) :: acc) k
    | Ask (NewCell Hole, k) -> tells t (Engine.advance place) acc (k (Ok (Engine.hole_of { t with place_of = place })))
    | Ask (Ruled (q, us), k) when Lang.role_of q = Makes -> tells t (Engine.advance place) acc (k (Ok (Engine.described t q us)))
    | _ -> None in
  let pending = List.filter_map (fun (t : task0) -> if equating t && List.mem t.group_of chain then Some (tells t t.place_of [] t.prog_of) else None) m.tasks in
  if List.mem None pending then None else
  (* a value is read as the least of those the equations posted on the
     chain hold equal to it (Machine.v `settled_value`): two values the
     language's equation took as one are one *)
  let posted = List.concat_map (fun h -> List.filter_map (function Equated (a, b) -> Some (a, b) | _ -> None)
                                         (Engine.posted_of m h)) chain in
  let rec closure seen =
    let next = List.filter_map (fun (a, b) -> if List.mem a seen && not (List.mem b seen) then Some b
                                 else if List.mem b seen && not (List.mem a seen) then Some a else None) posted in
    if next = [] then seen else closure (List.sort_uniq compare (next @ seen)) in
  let least v = List.fold_left (fun l u -> if before u l then u else l) v (closure [ v ]) in
  let eqs = List.map (fun (x, v) -> (x, least v)) (List.concat_map (fun h -> Engine.bindings (Engine.layer_of m h)) chain)
            @ List.concat_map Option.get pending in
  let s = Hashtbl.create 8 in
  let rec walk v = if Engine.is_hole v then (match Hashtbl.find_opt s v with Some w -> walk w | None -> v) else v in
  let rec occurs x v = let v = walk v in
    if Engine.is_hole v then v = x else match Codes.parts v with Some (_, a) -> List.exists (occurs x) a | None -> false in
  let rec unify a b = let a = walk a and b = walk b in
    if a = b then true
    else if Engine.is_hole a then (not (occurs a b) && (Hashtbl.replace s a b; true))
    else if Engine.is_hole b then (not (occurs b a) && (Hashtbl.replace s b a; true))
    else match Codes.parts a, Codes.parts b with
      | Some (h, xs), Some (k, ys) -> h = k && List.length xs = List.length ys && List.for_all2 unify xs ys
      | _ -> false in
  if not (List.for_all (fun (x, v) -> unify x v) eqs) then None else
  let holes = List.sort_uniq compare (List.concat_map (fun (x, v) -> x :: cells_of v) eqs) in
  let least r = List.fold_left (fun acc h -> if walk h = r && h < acc then h else acc) r holes in
  let rec full v = let v = walk v in
    if Engine.is_hole v then least v else match Codes.parts v with Some (h, a) -> Codes.make h (List.map full a) | None -> v in
  Some (List.map (fun h -> (h, full h)) holes)
let exact = Sys.getenv_opt "FINGERPRINT" = Some "exact"
(* What the search did, counted: the machines it stepped, each a call of
   the machine's `enabled`, and the fingerprints it took. *)
let stepped = ref 0 and fingerprinted = ref 0
let enabled l m =
  incr stepped;
  Engine.enabled l.improve l.final l.whole cells_of shape_of rebuild l.rule l.declare equate role_of before run_at to_end decided m
let fingerprint ?(log = true) ?(alike = false) (m : machine) =
  incr fingerprinted;
  let s x = Marshal.to_string x [Marshal.Closures; Marshal.No_sharing] in
  if exact && not alike then Digest.string (s (m.tasks, m.groups, m.awaiting, m.items, m.aside, m.verdicts, if log then m.said else [])) else
  let sorted f l = List.sort String.compare (List.map (fun x -> s (f x)) l) in
  let made_eqs l = List.filter (fun (f, _) -> match fact_of_code f with Made _ -> true | Owned _ -> false) l in
  let layer l = latest (List.filter (fun (f, _) -> match fact_of_code f with Owned _ -> true | Made _ -> false) l)
                @ (if alike then List.sort compare (made_eqs l) else made_eqs l) in
  (* a read posted holds its reader's continuation: sorted by its bytes *)
  let acts l = List.sort (fun a b -> String.compare (s a) (s b)) l in
  let group g = { g with layer = layer g.layer; made = List.sort compare g.made; posted = acts g.posted } in
  if alike then
    (* each group's store read by its meaning: the bindings of its chain
       and the equations its tasks still have to take apart, solved
       (`meaning`); the tasks that take them apart left out *)
    let group g = { g with layer = latest (List.filter (fun (f, _) -> match fact_of_code f with Owned _ -> true | Made _ -> false) g.layer)
                                   @ [ (0, Hashtbl.hash (meaning m g.gid)) ]; made = List.sort compare g.made;
                           (* an equation posted is read by its meaning, as the task that
                              takes it apart is: what it told is in the store *)
                           posted = acts (List.filter (function Equated _ -> false | _ -> true) g.posted) } in
    Digest.string (s (sorted Fun.id (List.filter (fun t -> not (equating t)) m.tasks), sorted group m.groups, sorted Fun.id m.awaiting,
                      sorted Fun.id m.items, sorted Fun.id m.aside, List.sort compare m.verdicts, if log then sorted Fun.id m.said else []))
  else
  Digest.string (s (sorted Fun.id m.tasks, sorted group m.groups, sorted Fun.id m.awaiting, sorted Fun.id m.items,
                    sorted Fun.id m.aside, List.sort compare m.verdicts,
                    if log then sorted Fun.id m.said else []))


(* `settled_stays` (rules/Independence.v): a step of a task outside a
   settled group, or of a group neither inside it nor around it, leaves
   it settled and with a step, or drops it with a group around it that
   failed. *)
let stays = ref (0, 0, None) and dropped_around = ref 0
let check_settled l sys (m : machine) =
  let settled m g = Engine.settled0 l.improve l.final l.whole cells_of shape_of rebuild l.rule l.declare equate role_of before run_at to_end decided m g in
  let group_step m g = Engine.group_step l.improve l.final l.whole cells_of shape_of rebuild l.rule l.declare equate role_of before run_at to_end decided m g in
  let gs = List.filter (fun g -> g.gid <> []) m.groups in
  List.iter (fun g ->
      let g = g.gid in
      if settled m g && group_step m g <> None then begin
        let after m' =
          let runs, fails, first = !stays in
          (* dropped, or dropped with a group around it: a trial around
             it that fails gives back what it took, [g] as it was then *)
          let gone = List.exists (fun h -> Engine.within m g h.gid && not (List.exists (fun h' -> h'.gid = h.gid) m'.groups)) m.groups in
          if gone then incr dropped_around;
          let ok = gone || (settled m' g && group_step m' g <> None) in
          stays := (runs + 1, (if ok then fails else fails + 1), (if ok || first <> None then first else Some (show_sys sys))) in
        List.iteri (fun i t ->
            if not (Engine.within m t.group_of g) then
              match Engine.step_task l.improve l.final l.whole cells_of shape_of rebuild l.rule l.declare equate role_of run_at decided m i t with Some m' -> after m' | None -> ())
          m.tasks;
        List.iter (fun h ->
            let h = h.gid in
            if h <> g && not (Engine.within m h g) && not (Engine.within m g h) then
              match group_step m h with Some m' -> after m' | None -> ()) gs
      end) gs

(* Local confluence (rules/Independence.v, `local_confluence`): any two
   steps enabled at a machine meet again, the log left out; a pair fails
   where it does not within 20 steps each. How many meet within one step
   each, and how many need more, is counted (`farther`, 13 for more than
   12): an equation taken apart by a task finds a clash in as many steps
   as the order of the tells left it to take apart, where another order
   met it at once; and an action posted by two runs runs at whichever
   posts it first, so the other order meets it once the action's own
   steps are taken, which may be more than 12. *)
let confluence = ref (0, 0, None)
(* What a step is, for the case analysis of `local_confluence`: a task's
   step by its verb and what it does, a group's step by which of a
   settled group's steps it is; and the group it is a step of. *)
let task_step (m : machine) (t : task0) (m' : machine) =
  let lost = List.exists (fun h -> not (List.exists (fun h' -> h'.gid = h.gid) m'.groups)) m.groups in
  let new_round = List.exists (fun h -> match h.kind with Round _ -> not (List.exists (fun h0 -> h0.gid = h.gid) m.groups) | _ -> false) m'.groups in
  match t.prog_of with
  | Ret _ -> (match t.stack with
              | [] -> "a task ends"
              | Back (_, Some _, _, _, _, _, _) :: _ -> "a rule answers its asker"
              | Back (_, None, _, _, _, _, _) :: _ -> "a put's body ends"
              | MainOf _ :: _ -> "a body answers its group"
              | CheckOf _ :: _ -> if lost then "a check fails" else "a check passes"
              | EquateOf _ :: _ -> if lost then "an equation found apart" else "an equation taken apart"
              | TookOf _ :: _ -> if lost then "a read taken up refuses" else "a read taken up ends"
              | BlockOf _ :: _ -> "a block's question answers")
  | Ask ((AtLeast _ | Final _), _) -> "a read"
  | Ask (Ruled _, _) -> if new_round then "a question opens a round" else "a question asked"
  | Ask (NewCell _, _) -> "a cell made"
  | Ask (_, _) -> "a reading of the scope"
  | Tell _ -> if lost then "a tell fails" else "a tell"
  | Check _ -> "a check made"
  | Put _ -> "a put entered"
  | Attempt _ -> "an attempt opened"
let group_step_kind (m : machine) (h : group) (m' : machine) =
  let after = List.find_opt (fun h' -> h'.gid = h.gid) m'.groups in
  if List.exists (fun h' -> (match h'.kind with Trial _ -> true | _ -> false) && h'.up = h.gid && not (List.exists (fun h0 -> h0.gid = h'.gid) m.groups)) m'.groups
  then "open a trial"
  else match h.main, h.kind, after with
    | Some (Refused _), _, _ -> "give a refusal"
    | Some (Ok _), Trial _, _ -> "keep a trial"
    | Some (Ok _), Round _, Some _ -> "start a round again"
    | Some (Ok _), Round _, None -> "keep a round"
    | _, _, Some _ when List.length m'.items < List.length m.items -> "choose an item"
    | Some (Ok _), _, None when List.length m'.said = List.length m.said -> "keep a group"
    | _ -> "refuse a stuck group"
let labelled l (m : machine) =
  let ts = List.concat (List.mapi (fun i t ->
      match Engine.step_task l.improve l.final l.whole cells_of shape_of rebuild l.rule l.declare equate role_of run_at decided m i t with
      | Some m' -> [ (task_step m t m', t.group_of, m') ] | None -> []) m.tasks) in
  let gs = List.concat_map (fun h -> if h.gid = [] then [] else
      match Engine.group_step l.improve l.final l.whole cells_of shape_of rebuild l.rule l.declare equate role_of before run_at to_end decided m h.gid with
      | Some m' -> [ ("group: " ^ group_step_kind m h m', h.gid, m') ] | None -> []) m.groups in
  ts @ gs

(* Each class of pair: the two kinds, how their groups stand, and how
   the two steps met: already equal, one step on one side only, one step
   each. *)
let classes : (string * string * string, (int array * string option array)) Hashtbl.t = Hashtbl.create 64
let classify l sys (m : machine) =
  let steps = labelled l m in
  let next m' = enabled l m' in
  let fp = fingerprint ~log:false ~alike:true in
  let here = List.map (fun (_, _, m') -> (fp m', List.map fp (next m'))) steps in
  let arr = Array.of_list (List.combine steps here) in
  Array.iteri (fun i ((ka, ga, _), (fa, na)) -> Array.iteri (fun j ((kb, gb, _), (fb, nb)) ->
      if i < j then begin
        let (k1, g1), (k2, g2) = if ka <= kb then (ka, ga), (kb, gb) else (kb, gb), (ka, ga) in
        let rel = if g1 = g2 then "same group" else if Engine.within m g1 g2 then "first inside second"
                  else if Engine.within m g2 g1 then "second inside first" else "apart" in
        let way = if fa = fb then 0 else if List.mem fa nb || List.mem fb na then 1
                  else if List.exists (fun x -> List.mem x nb) na then 2 else 3 in
        let counts, first = match Hashtbl.find_opt classes (k1, k2, rel) with
          | Some c -> c | None -> let c = (Array.make 4 0, Array.make 4 None) in Hashtbl.replace classes (k1, k2, rel) c; c in
        counts.(way) <- counts.(way) + 1;
        if first.(way) = None then first.(way) <- Some (show_sys sys)
      end) arr) arr

(* Pairs that do not meet in one step each: within how many steps each
   they do meet, up to 12. *)
let farther = Array.make 14 0
let faulted_pairs = ref 0
(* [kids] are the machines [m] steps to, each with what the search found
   of it where it visited it: its fingerprint alike and those of the
   machines it steps to, each machine fingerprinted and stepped once. *)
let check_confluence l sys m kids =
  if Sys.getenv_opt "CLASSES" <> None then classify l sys m;
  let next m = enabled l m in
  let reach (m', found) = match found with
    | Some (a, nexts) -> a :: nexts
    | None -> fingerprint ~log:false ~alike:true m' :: List.map (fingerprint ~log:false ~alike:true) (next m') in
  let reached = List.map reach kids and es = List.map fst kids in
  (* every machine within [k] steps of [m'], by fingerprint alike;
     machines are told apart as they are, since two alike machines may
     take different steps *)
  let within_steps k m' =
    let seen = Hashtbl.create 64 and alike = Hashtbl.create 64 in
    let rec go d ms = if d <= k then begin
        let fresh = List.filter (fun x -> let f = fingerprint ~log:false x in
                                          if Hashtbl.mem seen f then false
                                          else (Hashtbl.add seen f (); Hashtbl.replace alike (fingerprint ~log:false ~alike:true x) (); true)) ms in
        go (d + 1) (List.concat_map next fresh) end in
    go 0 [ m' ]; alike in
  let es_a = Array.of_list es in
  List.iteri (fun i a -> List.iteri (fun j b ->
      if i < j then begin
        let pairs, fails, first = !confluence in
        (* a fault ends the run: a pair that reaches one, or a frozen fact
           moved, which only the fault follows, is quasi-confluent only *)
        let faulty x = is_faulted x || Engine.moved_frozen l.improve l.whole shape_of rebuild before x <> None in
        if faulty es_a.(i) || faulty es_a.(j) then incr faulted_pairs else begin
        let meet = List.exists (fun x -> List.mem x b) a || begin
          let rec find k = if k > 20 then 21 else
              let sa = within_steps k es_a.(i) and sb = within_steps k es_a.(j) in
              if Hashtbl.fold (fun f () acc -> acc || Hashtbl.mem sb f) sa false then k else find (k + 1) in
          let k = find 2 in farther.(min k 13) <- farther.(min k 13) + 1; k <= 20 end in
        confluence := (pairs + 1, (if meet then fails else fails + 1),
                       (if meet || first <> None then first else Some (show_sys sys)))
        end
      end) reached) reached;
  ignore m

(* What no machine reached may hold, which the order theorems take as
   invariants (rules/Invariants.v, `wf`): two groups of one name, a hole
   made by two groups, a block's try open after the block has left; ups
   that leave the tree; a task, waiter or item in no group; a waiter not
   in the group around the one it waits for, or two for one group; a
   group other than Root or a block's with no waiter; a trial set aside
   twice or not a trial; a frame with anything beside its open trial; two
   tasks, waiters' tasks or items at one place; two tries or two groups
   of one block. *)

(* The place discipline (rules/Preserved.v, places_fresh and nested), as
   regions decided by their ends. A place is innermost first; [From p]
   is every place at or after [p] on its level, or under one; [Beyond p]
   the same but [p]; [Under p] strictly under [p]. *)
type region = From of int list | Beyond of int list | Under of int list
let rec drop_ n l = if n <= 0 then l else match l with [] -> [] | _ :: t -> drop_ (n - 1) t
let ends_with q t = let lq = List.length q and lt = List.length t in lq >= lt && drop_ (lq - lt) q = t
let before_tail q t = (* the element of q just before its tail t *)
  let lq = List.length q and lt = List.length t in
  if lq > lt && ends_with q t then Some (List.nth q (lq - lt - 1)) else None
(* The run a place is in: its suffix from the innermost step of a run's
   place (lang.ml, `run_at`), or none for a place of the text. A run
   stands at its own place, so a claim reaches only places of its run. *)
let run_region q =
  let rec go = function [] -> [] | h :: t as l -> if h >= Lang.run_step then l else go t in go q
let claim_place = function From p | Beyond p | Under p -> p
let in_region r q = run_region (claim_place r) = run_region q && match r with
  | From (h :: rest) -> (match before_tail q rest with Some e -> e >= h | None -> false)
  | Beyond (h :: rest) -> q <> h :: rest && (match before_tail q rest with Some e -> e >= h | None -> false)
  | Under p -> List.length q > List.length p && ends_with q p
  | _ -> false
let from_over p q = match p, q with (* From p and From q meet *)
  | h :: r, k :: s ->
      let lr = List.length r and ls = List.length s in
      if lr = ls then r = s
      else if lr < ls then (match before_tail s r with Some j -> j >= h | None -> false)
      else (match before_tail r s with Some j -> j >= k | None -> false)
  | _ -> false
let rec overlap a b = run_region (claim_place a) = run_region (claim_place b) && match a, b with
  | (From p | Beyond p), (From q | Beyond q) -> from_over p q
  | Under p, (From (k :: s) | Beyond (k :: s)) | (From (k :: s) | Beyond (k :: s)), Under p ->
      s = p || (List.length s < List.length p && (match before_tail p s with Some j -> j >= k | None -> false))
      || (List.length s > List.length p && ends_with s p)
  | Under p, Under q -> ends_with p q || ends_with q p
  | _ -> false
let terminal = function CheckOf _ | BlockOf _ -> true | _ -> false
let terminal_stack = function [ fr ] -> terminal fr | _ -> false
let rec frames_claim reg (m : machine) fs cur = match fs with
  | [] -> []
  | Back (_, None, _, _, _, _, _) :: rest -> cur @ frames_claim reg m rest cur
  | Back (_, Some _, _, _, _, pl, _) :: rest ->
      if terminal_stack rest then [] else let c = [ reg (Engine.advance pl) ] in c @ frames_claim reg m rest c
  | MainOf g :: _ -> (match Engine.kind_of m g with Frame | Try _ -> cur | _ -> [])
  | _ -> []
let task_claim reg m (t : task0) =
  if terminal_stack t.stack then (match t.prog_of with Ret _ -> [] | _ -> [ Under t.place_of ])
  else (match t.prog_of with Ret _ -> [] | _ -> [ reg t.place_of ]) @ frames_claim reg m t.stack [ reg t.place_of ]
let waiter_claim reg (m : machine) ((n, _), (t : task0)) =
  let h = List.find_opt (fun h -> h.gid = n) m.groups in
  let cur = match h with
    | Some h -> (match h.kind with
        | Trial _ -> [ reg t.place_of ]
        | Frame | Try _ -> (match h.main with Some _ -> [ reg h.ends ] | None -> [])
        | _ -> [])
    | None -> [] in
  cur @ frames_claim reg m t.stack cur
let claimants reg (m : machine) =
  List.map (fun t -> task_claim reg m t) m.tasks @ List.map (fun w -> waiter_claim reg m w) m.awaiting
  @ List.map (fun (_, t) -> task_claim reg m t) m.items
let rec nested p fs = match fs with
  | Back (_, Some _, _, _, _, pl, _) :: rest -> (p = pl || (List.length p > List.length pl && ends_with p pl)) && nested (Engine.advance pl) rest
  | Back (_, None, _, _, _, _, _) :: rest -> nested p rest
  | _ -> true
let places_fresh (m : machine) =
  let fs = Array.of_list (claimants (fun p -> From p) m) in
  let n = Array.length fs in
  let apart = ref true in
  for i = 0 to n - 1 do for j = i + 1 to n - 1 do
    if List.exists (fun a -> List.exists (overlap a) fs.(j)) fs.(i) then apart := false done done;
  let bs = claimants (fun p -> Beyond p) m in
  let names_free = List.for_all (fun h -> not (List.exists (List.exists (fun r -> in_region r h.gid)) bs)) m.groups in
  let items_free = List.for_all (fun (_, (t : task0)) ->
      not (List.exists (List.exists (fun r -> in_region r t.place_of)) (Array.to_list fs))) m.items in
  let opener_ok = List.for_all (fun (t : task0) ->
      not (List.length t.open_of = 1 && Engine.is_block m (Engine.frame_of m t.group_of) && Engine.here t.place_of = 0
           && not (terminal_stack t.stack))
      || not (List.exists (fun h -> h.kind = Try (Engine.block_of t)) m.groups)) m.tasks in
  let nest = List.for_all (fun (t : task0) -> nested t.place_of t.stack)
      (m.tasks @ List.map snd m.awaiting @ List.map snd m.items) in
  let all_tasks = m.tasks @ List.map snd m.awaiting @ List.map snd m.items in
  let places_nonempty = List.for_all (fun (t : task0) -> t.place_of <> [] &&
      List.for_all (function Back (_, _, _, _, _, pl, _) -> pl <> [] | _ -> true) t.stack) all_tasks in
  let unopened = List.for_all (fun (t : task0) -> t.open_of <> [] ||
      (match t.stack, t.prog_of with [ BlockOf _ ], _ -> true | [ _; BlockOf _ ], Ret _ -> true | _ -> false)) all_tasks in
  let no_root_task = List.for_all (fun (t : task0) -> t.group_of <> []) m.tasks in
  let block_alone = List.for_all (fun (t : task0) -> match t.stack with BlockOf _ :: rest -> rest = [] | _ -> true) m.tasks in
  let main_home = List.for_all (fun (t : task0) -> match t.stack with MainOf g :: _ -> Engine.within m t.group_of g | _ -> true) m.tasks in
  let mains = List.filter_map (fun (t : task0) -> match t.stack with MainOf g :: _ -> Some g | _ -> None) m.tasks in
  let main_once = List.length (List.sort_uniq compare mains) = List.length mains in
  (* the shape of every task (rules/Preserved.v, task_fit, unopened, bodied) *)
  let under_ pl p = List.length p > List.length pl && ends_with p pl in
  let rec tight p = function
    | Back (_, Some _, _, _, _, pl, _) :: rest -> under_ pl p && tight (Engine.advance pl) rest
    | Back (_, None, _, _, _, _, _) :: rest -> tight p rest
    | _ -> true in
  let rec outermost_ = function [] -> None | [ h ] -> Some h | _ :: t -> outermost_ t in
  let rec follows o = function
    | Back (_, Some _, _, _, op, _, _) :: rest ->
        (op = [] || outermost_ (List.map fst o) = outermost_ (List.map fst op)) && follows op rest
    | Back (_, None, _, _, op, _, _) :: rest -> op = o && follows o rest
    | _ -> true in
  let rec no_put_on_end = function
    | Back (_, None, _, _, _, _, _) :: rest -> not (terminal_stack rest) && no_put_on_end rest
    | _ :: rest -> no_put_on_end rest
    | [] -> true in
  let rec empty_open_on_block = function
    | Back (_, Some _, _, _, [], _, _) :: rest -> (match rest with [ BlockOf _ ] -> true | _ -> false) && empty_open_on_block rest
    | _ :: rest -> empty_open_on_block rest
    | [] -> true in
  let task_fit (t : task0) =
    (t.open_of <> [] || (match t.stack, t.prog_of with [ BlockOf _ ], _ -> true | [ _; BlockOf _ ], Ret _ -> true | _ -> false))
    && (tight t.place_of t.stack
        || (match t.prog_of, t.stack with
            | Ret _, Back (_, Some _, _, _, _, pl, _) :: rest -> pl = t.place_of && tight (Engine.advance t.place_of) rest
            | _ -> false))
    && no_put_on_end t.stack && empty_open_on_block t.stack && follows t.open_of t.stack in
  let fit = List.for_all task_fit all_tasks in
  let unopened_ = List.for_all (fun (t : task0) -> match t.stack, t.open_of, t.prog_of with
      | [ BlockOf b ], [], (Ask _ | Tell _ | Check _ | Put _ | Attempt _) ->
          not (List.exists (fun h -> h.kind = Try (key_of b [])) m.groups)
      | _ -> true) m.tasks in
  let has_main g (t : task0) = List.exists (function MainOf g' -> g' = g | _ -> false) t.stack in
  let main_deep = List.for_all (fun (t : task0) -> List.for_all (function MainOf g -> Engine.within m t.group_of g | _ -> true) t.stack) m.tasks in
  let main_one = List.for_all (fun h -> List.length (List.filter (has_main h.gid) m.tasks) <= 1) m.groups in
  let rec backs_then_block = function
    | [ BlockOf _ ] -> true | Back _ :: rest -> backs_then_block rest | _ -> false in
  let block_deep = List.for_all (fun (t : task0) ->
      not (List.exists (function BlockOf _ -> true | _ -> false) t.stack) || backs_then_block t.stack) m.tasks in
  let items_checks = List.for_all (fun (_, (t : task0)) -> t.group_of <> [] && (match t.stack with [ CheckOf _ ] -> true | _ -> false)) m.items in
  let mains_live = List.for_all (fun (t : task0) ->
      List.for_all (function MainOf g -> List.exists (fun h -> h.gid = g) m.groups | _ -> true) t.stack) all_tasks in
  (* the key a task names holes with: its outermost open question, or, with
     none open, its block's (rules/Preserved.v, hole_keys) *)
  let block_key_of (t : task0) =
    if t.open_of <> [] then outermost_ (List.map fst t.open_of)
    else match List.rev t.stack with BlockOf b :: _ -> Some (key_of b []) | _ -> None in
  let body_key = List.for_all (fun ((n, _), (w : task0)) ->
      List.for_all (fun (t : task0) -> not (has_main n t) || block_key_of t = block_key_of w) m.tasks) m.awaiting in
  [ ("every MainOf names a live group", mains_live); ("a body and its waiter share the block", body_key);
    ("task fit", fit); ("unopened", unopened_); ("a body's frames within its group", main_deep);
    ("one body thread per group", main_one); ("a block's frames: returns, then the block", block_deep);
    ("an item is a check outside Root", items_checks);
    ("no task in Root", no_root_task); ("a block's question alone on its frame", block_alone);
    ("a body within its group", main_home); ("one body per group", main_once);
    ("places nonempty", places_nonempty); ("a task with nothing open is its block's", unopened);
    ("claims apart", !apart); ("no name in a claim", names_free); ("no item in a claim", items_free);
    ("no try while a task may open it", opener_ok); ("frames nested", nest) ]

let broken = ref (0, 0, None)
let broken_why = Hashtbl.create 16
(* A task that takes an equation apart runs no question and reads
   nothing: the place discipline and the shape of a question's task are
   not of it. It stands in a live group, and makes holes of its own run
   and tells, until it answers. *)
let rec only_tells = function Ret _ -> true | Tell (Made _, _, k) -> only_tells k
  | Ask (NewCell Hole, k) -> only_tells (k (Ok 0))
  | Ask (Ruled (q, _), k) when Lang.role_of q = Makes -> only_tells (k (Ok 0)) | _ -> false
let rec checks_of ?l (m : machine) =
  let equations_tell = List.for_all (fun (t : task0) -> not (equating t) ||
      (only_tells t.prog_of && List.exists (fun h -> h.gid = t.group_of) m.groups)) m.tasks in
  let m = { m with tasks = List.filter (fun t -> not (equating t)) m.tasks } in
  let ids = List.map (fun g -> g.gid) m.groups in
  let open_tries = List.filter_map (fun g -> match g.kind with Try b -> Some b | _ -> None) m.groups in
  let blocks = List.filter_map (fun g -> match g.kind with Block q -> Some q | _ -> None) m.groups in
  let left_ = List.map (fun (q, _) -> key_of q []) m.verdicts in
  let distinct l = List.length (List.sort_uniq compare l) = List.length l in
  (* a group lists each hole it made once; a hole stands in every group
     that made it *)
  let made_once = List.for_all (fun g -> distinct g.made) m.groups in
  let find g = List.find_opt (fun h -> h.gid = g) m.groups in
  let is_group g = find g <> None in
  let up_of g = match find g with Some h -> h.up | None -> [] in
  let rec reaches_root g n = g = [] || (n > 0 && is_group g && reaches_root (up_of g) (n - 1)) in
  let tree = is_group [] && up_of [] = []
             && List.for_all (fun h -> h.gid = [] || (is_group h.up && h.up <> h.gid && reaches_root h.up (List.length ids))) m.groups in
  let waiters = List.map (fun ((g, _), _) -> g) m.awaiting in
  let waiters_ok = distinct waiters
    && List.for_all (fun ((g, _), t) -> match find g with Some h -> t.group_of = h.up | None -> false) m.awaiting
    && List.for_all (fun h -> match h.kind with Root | Block _ -> true | _ -> List.mem h.gid waiters) m.groups in
  let in_groups = List.for_all (fun t -> is_group t.group_of) m.tasks
    && List.for_all (fun ((g, _), _) -> is_group g) m.items
    && List.for_all (fun (_, t) -> is_group t.group_of) m.items in
  let trials = List.map (fun (Aside (x, _)) -> x) m.aside in
  let aside_once = distinct trials in
  let aside_live = List.for_all (fun x -> match find x with Some h -> (match h.kind with Trial _ -> true | _ -> false) | None -> false) trials in
  let trial_aside = List.for_all (fun h -> (match h.kind with Trial _ -> false | _ -> true) || List.mem h.gid trials) m.groups in
  let aside_fresh = List.for_all (fun (Aside (x, Saved (_, _, ws, _, _))) ->
      not (List.exists (fun ((g, _), _) -> g = x) ws)) m.aside in
  let frame_ok = List.for_all (fun h -> (match h.kind with Trial _ -> false | _ -> true) ||
      (not (List.exists (fun t -> t.group_of = h.up) m.tasks)
       && not (List.exists (fun x -> x.up = h.up && x.gid <> h.up && x.gid <> h.gid) m.groups)
       && not (List.exists (fun ((g, _), _) -> g = h.up) m.items))) m.groups in
  let openers = List.filter_map (fun t -> match t.prog_of with Attempt _ when t.stage_of > 0 -> Some (t.group_of, t.place_of) | _ -> None) m.tasks in
  let item_places = List.map (fun ((_, st), t) -> (st, t.place_of)) m.items in
  (* The holes' equations are a store whose meaning is their unifier:
     inside a frame it may name holes made around it, and a chain of
     layers may disagree until the frame whose script the store around
     refuses fails. The four invariants of layers below are of the facts a
     block owns; of the holes, each layer's equations name only holes made
     around it ("equations around"). *)
  let owned_fact f = match fact_of_code f with Owned _ -> true | Made _ -> false in
  (* what the layers from a group out to the innermost round hold of a
     fact joins (rules/Invariants.v, consistent) *)
  let consistent = match l with
    | None -> true
    | Some l ->
        let latest layer f = List.assoc_opt f layer in
        let rec stretch g n = if n = 0 then [] else
            match find g with
            | None -> []
            | Some h -> (match h.kind with Round _ -> [h] | _ -> if g = [] then [h] else h :: stretch h.up (n - 1)) in
        List.for_all (fun g ->
            let hs = stretch g.gid (List.length ids + 1) in
            let facts = List.filter owned_fact (List.sort_uniq compare (List.concat_map (fun h -> List.map fst h.layer) hs)) in
            List.for_all (fun f ->
                let vs = List.filter_map (fun h -> latest h.layer f) hs in
                let rec join acc = function
                  | [] -> true
                  | v :: rest -> (match acc with None -> join (Some v) rest
                                 | Some w -> (match l.improve f w v with Some x -> join (Some x) rest | None -> false)) in
                join None vs) facts) m.groups in
  (* what a read sees of a fact, the layers from Root in to a group but
     those a round keeps provisional, joins (rules/Invariants.v,
     reads_join) *)
  let reads_join = match l with
    | None -> true
    | Some l ->
        List.for_all (fun g ->
            let hs = Engine.chain m g.gid in
            let facts = List.filter owned_fact (List.sort_uniq compare (List.concat_map (fun h -> List.map fst (Engine.layer_of m h)) hs)) in
            List.for_all (fun f ->
                let seen = List.filter (fun h -> match Engine.round_around m h with
                    | Some r -> Engine.made_inside0 m r f | None -> true) hs in
                let vs = List.filter_map (fun h -> List.assoc_opt f (Engine.layer_of m h)) seen in
                let rec join acc = function
                  | [] -> true
                  | v :: rest -> (match acc with None -> join (Some v) rest
                                 | Some w -> (match l.improve f w v with Some x -> join (Some x) rest | None -> false)) in
                join None vs) facts) m.groups in
  (* every fact in a group's layer, Root's aside, was made inside the
     group's frame (rules/Invariants.v, layers_home) *)
  let rec within_ g a n = g = a || (n > 0 && g <> [] && within_ (up_of g) a (n - 1)) in
  let through_ g = match find g with Some h -> (match h.kind with Trial _ | Round _ -> true | _ -> false) | None -> false in
  let rec frame_of_ g n = if n > 0 && through_ g then frame_of_ (up_of g) (n - 1) else g in
  let n_ = List.length ids + 1 in
  let made_inside_ home f = match fact_of_code f with
    | Made c -> List.exists (fun x -> within_ x.gid home n_ && List.mem c x.made) m.groups
    | Owned (b, _) -> List.exists (fun x -> within_ x.gid home n_ &&
        (match x.kind with Try b' -> b' = b | Block q -> key_of q [] = b | _ -> false)) m.groups in
  (* a block's fact read whole may be told in a group inside the
     block's try (Machine.v, takes_tell) *)
  let in_try_ g f = (match l with Some l -> l.whole f <> None | None -> false) && (match fact_of_code f with
    | Owned (b, _) -> List.exists (fun x -> (match x.kind with Try b' -> b' = b | _ -> false) && within_ g x.gid n_) m.groups
    | Made _ -> false) in
  let layers_home = List.for_all (fun h -> h.gid = [] ||
      List.for_all (fun (f, _) -> not (owned_fact f) || made_inside_ (frame_of_ h.gid n_) f || in_try_ h.gid f) h.layer) m.groups in
  let rec chain_ g n = if n > 0 && g <> [] then g :: chain_ (up_of g) (n - 1) else [ g ] in
  let made_around g c = List.exists (fun g -> match find g with Some x -> List.mem c x.made | None -> false) (chain_ g n_) in
  let equations_around = List.for_all (fun h ->
      List.for_all (fun (f, v) -> match fact_of_code f with
          | Owned _ -> true
          | Made c -> made_around h.gid c &&
                      (match Engine.holes_of shape_of v with Some hs -> List.for_all (made_around h.gid) hs | None -> false)) h.layer)
      m.groups in
  (* a layer binds a hole once, and no view holds a cycle as a step ends *)
  let layers_agree = List.for_all (fun h ->
      let bound = List.map fst (Engine.bindings h.layer) in
      List.length (List.sort_uniq compare bound) = List.length bound
      && Engine.cycle_in shape_of (Engine.store_at m h.gid) = None) m.groups in
  (* shape facts (rules/Invariants.v, root_kind, items_home, blocks_top)
     and the stronger layers_on_way: a layer's facts were made on its way
     up to its frame *)
  let root_kind = (match find [] with Some h -> h.kind = Root | None -> false) in
  let items_home = List.for_all (fun ((g, _), t) -> g = t.group_of) m.items in
  let blocks_top = List.for_all (fun h -> match h.kind with Block _ -> h.up = [] | _ -> true) m.groups in
  let rec to_frame_ g n = if n > 0 && through_ g then g :: to_frame_ (up_of g) (n - 1) else [g] in
  let makes x f = match fact_of_code f with
    | Made c -> List.mem c x.made
    | Owned (b, _) -> (match x.kind with Try b' -> b' = b | Block q -> key_of q [] = b | _ -> false) in
  let layers_on_way = List.for_all (fun h -> h.gid = [] ||
      List.for_all (fun (f, _) -> not (owned_fact f) || in_try_ h.gid f
                                  || List.exists (fun g -> match find g with Some x -> makes x f | None -> false)
                                    (to_frame_ h.gid n_)) h.layer) m.groups in
  (* while a block's try is open, every layer holding a fact the block
     owns is inside the try (rules/Invariants.v, owned_in_try) *)
  let owned_in_try = List.for_all (fun ht -> match ht.kind with
      | Try b -> List.for_all (fun h -> List.for_all (fun (f, _) -> match fact_of_code f with
                   | Owned (b', _) when b' = b -> within_ h.gid ht.gid n_
                   | _ -> true) h.layer) m.groups
      | _ -> true) m.groups in
  (* Root holds a cell only where Root made it (rules/Invariants.v,
     root_cells_home) *)
  let root_cells_home = (match find [] with
      | Some r -> List.for_all (fun (f, _) -> match fact_of_code f with Made c -> List.mem c r.made | Owned _ -> true) r.layer
      | None -> true) in
  (* right under Root only blocks (rules/Invariants.v, only_blocks_under_root) *)
  let under_root = List.for_all (fun h -> h.gid = [] || h.up <> [] || (match h.kind with Block _ -> true | _ -> false)) m.groups in
  (* a round's layer, of a block's fact made inside the round, stands on
     a maker on the layer's way out inside the round (rules/Invariants.v,
     inner_makers_on_way); a hole stands in every group that made it *)
  let inner_makers = List.for_all (fun h ->
      match Engine.round_around m h.gid with
      | None -> true
      | Some r -> List.for_all (fun (f, _) -> not (owned_fact f) || not (Engine.made_inside0 m r f) ||
                    List.exists (fun x -> Engine.within m x r && (match find x with Some y -> makes y f | None -> false))
                      (Engine.chain m h.gid)) h.layer) m.groups in
  let all_tasks = m.tasks @ List.map snd m.awaiting @ List.map snd m.items in
  (* stage and level of every task (rules/Preserved.v, task_level) *)
  let task_level = match l with
    | None -> true
    | Some l ->
        let stage_of_key k = (l.declare (fst (Codes.of_nat k))).stage in
        let at_stage o st = match o with (k, _) :: _ -> st = stage_of_key k | [] -> true in
        let level o p = match o with
          | [] -> List.length p = 1
          | [ (k, _) ] -> stage_of_key k <> 0 || List.length p = 2
          | _ -> true in
        (* a run's place is its own, apart from the questions open *)
        List.for_all (fun (t : task0) -> t.run_of <> None ||
            at_stage t.open_of t.stage_of && level t.open_of t.place_of
            && List.for_all (function
                | Back (_, None, _, _, op, _, st) -> at_stage op st
                | Back (_, Some _, _, _, op, pl, st) -> at_stage op st && level op pl
                | _ -> true) t.stack) all_tasks in
  (* the places a frame, try or round keeps for what runs inside it
     (regions_fresh), clauses 1, 2 and 5 *)
  let within_m x g = within_ x g n_ in
  let regions_fresh = List.for_all (fun (((g, _), (u : task0)) as w) ->
      match find g with
      | Some h -> (match h.kind with
          | Frame | Try _ | Round _ ->
              let rt = match h.kind with Round (_, _, _, st) -> st | _ -> u in
              ignore rt;
              let outside_tasks = List.filter (fun (t : task0) -> not (within_m t.group_of g)) m.tasks in
              let outside_waiters = List.filter (fun ((a, _), (t : task0)) -> a <> g && not (within_m t.group_of g)) m.awaiting in
              let outside_items = List.filter (fun (_, (t : task0)) -> not (within_m t.group_of g)) m.items in
              let froms = [ From g ] :: List.map (task_claim (fun p -> From p) m) outside_tasks
                          @ List.map (waiter_claim (fun p -> From p) m) outside_waiters
                          @ List.map (fun (_, t) -> task_claim (fun p -> From p) m t) outside_items in
              let beyonds = [ Beyond g ] :: List.map (task_claim (fun p -> Beyond p) m) outside_tasks
                            @ List.map (waiter_claim (fun p -> Beyond p) m) outside_waiters
                            @ List.map (fun (_, t) -> task_claim (fun p -> Beyond p) m t) outside_items in
              let fa = Array.of_list froms in
              let ok = ref true in
              for i = 0 to Array.length fa - 1 do for j = i + 1 to Array.length fa - 1 do
                if List.exists (fun a -> List.exists (overlap a) fa.(j)) fa.(i) then ok := false done done;
              let gs = List.filter (fun x -> not (within_m x.gid g)) m.groups in
              !ok && List.for_all (fun x -> not (List.exists (List.exists (fun r -> in_region r x.gid)) beyonds)) gs
              && List.for_all (fun (_, (t : task0)) -> not (List.exists (List.exists (fun r -> in_region r t.place_of)) froms)) outside_items
              && (ignore w; true)
          | _ -> true)
      | None -> true) m.awaiting in
  let mains_around = List.for_all (fun (t : task0) ->
      List.for_all (function MainOf g -> within_m t.group_of g | _ -> true) t.stack) all_tasks in
  let waiter_place = List.for_all (fun ((g, _), (u : task0)) -> match find g with
      | Some h -> (match h.kind with
          | Frame | Try _ | Trial _ -> u.place_of = Engine.advance g
          | Round _ -> g = 0 :: u.place_of
          | _ -> true)
      | None -> true) m.awaiting in
  let ends_level = List.for_all (fun h -> match h.kind, h.main with
      | (Frame | Try _), Some _ -> (match h.gid, h.ends with
          | g0 :: rest, j :: erest -> j >= g0 && erest = rest
          | _ -> false)
      | _ -> true) m.groups in
  let no_block_waiter = List.for_all (fun ((g, _), _) -> match find g with
      | Some h -> (match h.kind with Block _ -> false | _ -> true) | None -> true) m.awaiting in
  (* of `tries` (rules/Invariants.v): a cell made is a hole, and a try
     lies inside its block's group *)
  let made_holes = List.for_all (fun h -> List.for_all Engine.is_hole h.made) m.groups in
  let try_in_block = List.for_all (fun h -> match h.kind with
      | Try b -> List.exists (fun hb -> (match hb.kind with Block q -> key_of q [] = b | _ -> false) && within_ h.gid hb.gid n_) m.groups
      | _ -> true) m.groups in
  (* round_starts: a round's start task asks its rule in the round *)
  let round_starts = List.for_all (fun h -> match h.kind with
      | Round (_, key, x, st) -> st.stack = [ MainOf h.gid ] && st.place_of = h.gid && st.group_of = h.gid
                                 && (match st.open_of with (k, Some x') :: _ -> k = key && x' = x | _ -> false)
      | _ -> true) m.groups in
  (* a body returns to its group on the group's level *)
  let returns_level = List.for_all (fun (t : task0) ->
      let rec walk p = function
        | Back (_, Some _, _, _, _, pl, _) :: rest -> walk pl rest
        | Back (_, None, _, _, _, _, _) :: rest -> walk p rest
        | MainOf g :: _ -> (match find g, p with
            | Some h, j :: rest -> (match h.kind with
                | Frame | Try _ | Round _ -> (match g with g0 :: grest -> j >= g0 && rest = grest | [] -> false)
                | Trial _ -> rest = g
                | _ -> true)
            | _ -> true)
        | _ -> true in
      walk t.place_of t.stack) all_tasks in
  (* every task lies within its block's group *)
  let in_block = List.for_all (fun (t : task0) ->
      let rec outermost_ = function [] -> None | [ h ] -> Some h | _ :: r -> outermost_ r in
      let b = match outermost_ (List.map fst t.open_of) with
        | Some b -> Some b
        | None -> (match List.rev t.stack with BlockOf q :: _ -> Some (key_of q []) | _ -> None) in
      match b with
      | None -> false
      | Some b -> List.exists (fun hb -> (match hb.kind with Block q -> key_of q [] = b | _ -> false)
                                          && within_ t.group_of hb.gid n_) m.groups) all_tasks in
  (* nothing beside a trial steps, and a round with an answer throws *)
  let beside_still = match l with
    | None -> true
    | Some l ->
        List.for_all (fun h -> (match h.kind with Trial _ -> false | _ -> true) ||
          (let f = Engine.frame_of m h.gid in
           let beside g = within_ g f n_ && not (within_ g h.up n_) in
           List.for_all (fun x -> x) (List.mapi (fun i (t : task0) ->
               not (beside t.group_of) || Engine.step_task l.improve l.final l.whole cells_of shape_of rebuild l.rule l.declare equate role_of run_at decided m i t = None) m.tasks)
           && List.for_all (fun x -> not (beside x.gid) || x.gid = [] ||
                Engine.group_step l.improve l.final l.whole cells_of shape_of rebuild l.rule l.declare equate role_of before run_at to_end decided m x.gid = None) m.groups)) m.groups in
  let rounds_throw = match l with
    | None -> true
    | Some l ->
        List.for_all (fun h -> match h.kind, h.main with
          | Round (q, _, x, _), Some (Ok v) -> (match (l.declare q).join_of x v with Some y -> y <> x | None -> true)
          | _ -> true) m.groups in
  (* try_keys and a round's waiter (rules/Preserved.v) *)
  let rec outermost_k = function [] -> None | [ h ] -> Some h | _ :: r -> outermost_k r in
  let hole_key (t : task0) = match t.open_of, t.stack with
    | [], [ BlockOf b ] -> Some (key_of b [])
    | o, _ -> outermost_k (List.map fst o) in
  let try_keys = List.for_all (fun ((g, _), (u : task0)) -> match find g with
      | Some h -> (match h.kind with Try b -> hole_key u = Some b | _ -> true) | None -> true) m.awaiting in
  let round_waiter = List.for_all (fun ((g, _), (u : task0)) -> match find g with
      | Some h -> (match h.kind with Round (_, _, _, st) -> (match st.open_of with _ :: rest -> u.open_of = rest | [] -> false) | _ -> true)
      | None -> true) m.awaiting in
  (* with the join on, a hole no rule decides that a layer binds to a
     rigid head over arguments is bound to its imitation: that head over
     the parts named by the hole, the head and the place (Machine.v,
     `told_value`) *)
  let imitates = not !Codes.imitating || List.for_all (fun g -> List.for_all (fun (x, v) ->
      decided x || (match shape_of v with
        | Rigid (h, (_ :: _ as a)) -> v = rebuild h (List.mapi (fun i _ -> Engine.part_name x h i) a)
        | _ -> true)) (Engine.bindings g.layer)) m.groups in
  let checks = places_fresh m @ [ ("a told rigid value is imitated", imitates); ("a try names with its block", try_keys); ("a round's waiter asked it", round_waiter); ("nothing beside a trial steps", beside_still); ("a round with an answer throws", rounds_throw); ("round starts", round_starts); ("returns on the level", returns_level); ("tasks in their block", in_block); ("cells made are holes", made_holes); ("a try inside its block", try_in_block); ("task level", task_level); ("regions fresh", regions_fresh); ("mains around", mains_around);
    ("waiter place", waiter_place); ("ends level", ends_level); ("no waiter for a block", no_block_waiter);

    ("root kind", root_kind); ("items home", items_home); ("blocks top", blocks_top);
    ("layers on way", layers_on_way); ("only blocks under Root", under_root); ("inner makers on the way", inner_makers);
    ("owned facts in their try", owned_in_try); ("Root's cells its own", root_cells_home);
    ("layers home", layers_home); ("equations around", equations_around); ("layers agree", layers_agree);
    ("consistent", consistent); ("reads join", reads_join);
    ("names once", distinct ids);
    ("no try after leaving", not (List.exists (fun b -> List.mem b left_) open_tries));
    ("tree", tree); ("waiters", waiters_ok); ("in groups", in_groups); ("trials set aside once", aside_once); ("set aside only for live trials", aside_live);
    ("every trial set aside", trial_aside); ("nothing set aside waits for its trial", aside_fresh);
    ("trial holds frame", frame_ok); ("openers at distinct places", distinct openers); ("items at distinct places", distinct item_places);
    ("one try, one group per block", distinct open_tries && distinct blocks); ("an equation's task only makes holes and tells", equations_tell);
    ("a group makes a hole once", made_once) ] in
  (* what a trial set aside gives back is sound too (rules/Preserved.v, sound) *)
  let restored = List.concat_map (fun (Aside (x, _)) ->
      List.map (fun (k, v) -> ("restored: " ^ k, v)) (checks_of ?l (Engine.ended m x None (Refused Engine.taken_back)))) m.aside in
  (* what a trial gives back lands inside its frame (rules/Invariants.v,
     gives_back_inside) *)
  let back_inside = List.for_all (fun (Aside (x, Saved (ts, gs, ws, its, xs))) ->
      let back = Engine.drop m x None in
      let inside g = Engine.within back g (Engine.up_of m x) in
      let strictly g = inside g && g <> Engine.up_of m x in
      List.for_all (fun h -> strictly h.gid) gs && List.for_all (fun (t : task0) -> inside t.group_of) ts
      && List.for_all (fun ((g, _), (t : task0)) -> strictly g && inside t.group_of) ws
      && List.for_all (fun ((g, _), (t : task0)) -> inside g && inside t.group_of) its
      && List.for_all (fun (Aside (y, _)) -> strictly y) xs) m.aside in
  checks @ restored @ [ ("what a trial gives back lands in its frame", back_inside) ]

let check_invariants ?l name (m : machine) =
  let checks = checks_of ?l m in
  let ok = List.for_all snd checks in
  List.iter (fun (k, v) -> if not v && not (Hashtbl.mem broken_why k) then Hashtbl.add broken_why k (Lazy.force name)) checks;
  let runs, fails, first = !broken in
  broken := (runs + 1, (if ok then fails else fails + 1), (if ok || first <> None then first else Some (Lazy.force name)))

(* Whether each state reached is checked for local confluence and
   settled_stays. *)
(* ------------------------------------------------------------ the corpus *)

(* `./wide dump FILE` writes, for each system of the quick check whose
   every order ends alike, the system and how it ends, for another
   engine to run and compare (compiler/crates/luminus_machine/CLAUDE.md, "How it is checked").
   A value is written as the tree of Cantor pairs it codes, `(p A B)`, and
   one more than a code as `(s A)`, so it reads the same whatever number
   the table gave it. *)
let dump : out_channel option ref = ref None
let tree v =
  let written = content v in
  let rec has i = i + 4 <= String.length written && (String.sub written i 4 = "(raw" || has (i + 1)) in
  if has 0 then by_codes := true;
  written
let block_index k = List.find_opt (fun b -> block_key b = k) [0; 1; 2; 3]
let dump_fact f = match fact_of_code f with
  | Owned (b, n) -> (match block_index b with Some i -> Printf.sprintf "(own %d %d)" i n | None -> Printf.sprintf "(own %s %d)" (tree b) n)
  | Made c -> Printf.sprintf "(cell %s)" (tree c)
let rec sv = function
  | Lit n -> Printf.sprintf "(lit %d)" n | Var i -> Printf.sprintf "(var %d)" i
  | Term (h, args) -> Printf.sprintf "(term %d%s)" h (String.concat "" (List.map (fun a -> " " ^ sv a) args))
  | Part (i, j) -> Printf.sprintf "(part %d %d)" i j
  | Arg (i, j) -> Printf.sprintf "(arg %d %d)" i j
let sf = function Own (b, n) -> Printf.sprintf "(own %d %d)" b n | Cell i -> Printf.sprintf "(cell %d)" i | Coded i -> Printf.sprintf "(coded %d)" i
  | Named v -> Printf.sprintf "(named %s)" (sv v)
let sq = function
  | QFinal f -> "(final " ^ sf f ^ ")" | QAtLeast (f, v) -> Printf.sprintf "(at-least %s %s)" (sf f) (sv v)
  | QHole -> "hole" | QName -> "name" | QRuled k -> Printf.sprintf "(ruled %d)" k
  | QDepth -> "depth" | QForce -> "force" | QValue -> "value" | QRuledIn k -> Printf.sprintf "(ruled-in %d)" k
  | QRuledAt (k, l) -> Printf.sprintf "(ruled-at %d %d)" k l
  | QAnyFilled xs -> Printf.sprintf "(any-filled%s)" (String.concat "" (List.map (fun x -> " " ^ sv x) xs))
  | QSettled x -> Printf.sprintf "(settled %s)" (sv x)
  | QAsItIs x -> Printf.sprintf "(as-it-is %s)" (sv x)
  | QEach x -> Printf.sprintf "(each %s)" (sv x)
  | QMade (k, xs) -> Printf.sprintf "(made %d%s)" k (String.concat "" (List.map (fun x -> " " ^ sv x) xs))
  | QDecide (x, v) -> Printf.sprintf "(decide %s %s)" (sv x) (sv v)
let rec sp = function
  | PRet (Some v) -> Printf.sprintf "(ok %d)" v | PRet None -> "refused" | PRefuse d -> Printf.sprintf "(refuse %d)" d
  | PAsk (q, a, b) -> Printf.sprintf "(ask %s %s %s)" (sq q) (sp a) (sp b)
  | PTell (f, v, k) -> Printf.sprintf "(tell %s %s %s)" (sf f) (sv v) (sp k)
  | PCheck (q, v, k) -> Printf.sprintf "(check %d %s %s)" q (sv v) (sp k)
  | PCheckIn (q, v, k) -> Printf.sprintf "(check-in %d %s %s)" q (sv v) (sp k)
  | PAttempt (b, a, c) -> Printf.sprintf "(attempt %s %s %s)" (sp b) (sp a) (sp c)
  | PDefine (v, b, k) -> Printf.sprintf "(define %s %s %s)" (sv v) (sp b) (sp k)
  | PPut (pe, b, k) -> Printf.sprintf "(put %s %s %s)" (match pe with PBind -> "bind" | PContext -> "context") (sp b) (sp k)
  | PGive v -> Printf.sprintf "(give %s)" (sv v)
  | PRefuseOf v -> Printf.sprintf "(refuse-of %s)" (sv v)
  | PSame (a, b, y, n) -> Printf.sprintf "(same %s %s %s %s)" (sv a) (sv b) (sp y) (sp n)
  | PCheckAt (q, l, v, k) -> Printf.sprintf "(check-at %d %d %s %s)" q l (sv v) (sp k)
  | PDefineOr (v, b, y, n) -> Printf.sprintf "(define-or %s %s %s %s)" (sv v) (sp b) (sp y) (sp n)
(* How a machine ended: the verdicts and the blocks' facts in Root; the
   facts waited on; what the tries met. *)
let dump_ending blocks (m : machine) =
  let verdict b = match List.assoc_opt (block_kind b) m.verdicts with
    | Some (Ok v) -> if v >= 1 then Printf.sprintf "(%d answer %d)" b (v - 1) else Printf.sprintf "(%d refused)" b
    | Some (Refused _) -> Printf.sprintf "(%d refused)" b | None -> Printf.sprintf "(%d open)" b in
  let root = match List.find_opt (fun g -> g.gid = []) m.groups with Some g -> g.layer | None -> [] in
  let owned = List.map (fun (f, v) -> Printf.sprintf "(%s %s)" (dump_fact f) (tree v)) (owned_only root) in
  let said f = List.sort compare (List.filter_map (fun (k, w) -> match block_index k with
      | Some b when List.mem b blocks -> Option.map (fun s -> Printf.sprintf "(%d %s)" b s) (f w) | _ -> None) m.said) in
  let waited = said (function Waited f -> Some (dump_fact f) | _ -> None) in
  let met = said (function
      | Clash (f, v) -> Some (Printf.sprintf "clash %s %s" (dump_fact f) (tree v))
      | Unmet (q, a) -> Some (Printf.sprintf "unmet %d %s" q (tree a))
      | Gave d -> Some (Printf.sprintf "gave %s" (tree d)) | Waited _ -> None
      (* an equation's two values in the order of their text: the machine
         orders them by codes the table gave out *)
      | Unequal (a, b) -> let a, b = tree a, tree b in Some (Printf.sprintf "unequal %s %s" (min a b) (max a b))
      | Cycle (x, v) -> Some (Printf.sprintf "cycle %s %s" (tree x) (tree v))
      | Untaken (_, v) -> Some (Printf.sprintf "untaken %s" (tree v))
      | FedBack (f, _, _) -> Some (Printf.sprintf "fed-back %s" (dump_fact f))
      | Twice (x, _) -> Some (Printf.sprintf "twice %s" (tree x))) in
  let list name items = "(" ^ String.concat " " (name :: items) ^ ")" in
  (list "verdicts" (List.map verdict blocks) ^ " " ^ list "owned" (List.sort compare owned), list "waited" waited, list "met" met)
let dumped : (string * string * string) list ref = ref []
let dumps = ref 0 and written : (string, unit) Hashtbl.t = Hashtbl.create 4096
(* The system and how it ends, where every order ends alike in its
   verdicts and facts; a log that follows the order is written `varies`. *)
let dump_system sys was_cut =
  match !dump, !dumped with
  | Some out, ((core, _, _) as first) :: rest when not was_cut && not !by_codes && List.for_all (fun (c, _, _) -> c = core) rest ->
      let (_, waited, met) = first in
      let same f = List.for_all (fun e -> f e = f first) rest in
      let system = String.concat " " (List.map (fun (k, w) -> Printf.sprintf "(%d %s)" k (sp w)) (List.sort compare sys)) in
      if not (Hashtbl.mem written system) then begin
        Hashtbl.add written system ();
        incr dumps;
        Printf.fprintf out "(case (system %s) %s %s %s)\n" system
          core (if same (fun (_, w, _) -> w) then waited else "(waited varies)") (if same (fun (_, _, m) -> m) then met else "(met varies)")
      end
  | _ -> ()

(* `alike_steps`: two machines reached, alike but not the same, reach the
   same endings, verdicts and facts. Alike machines need not take the same
   steps: one may still have an equation to take apart that the other has
   taken apart already. The first machine of each class is kept with its
   endings. The log is left out, as `alike` leaves it: which equation a
   group is logged with follows the order of its tells. *)
let alike_steps = ref (0, 0, None)
(* A machine as text, for a pair that does not step alike. *)
let show_machine (m : machine) =
  let ints l = "[" ^ String.concat ";" (List.map string_of_int l) ^ "]" in
  let kind = function Root -> "root" | Block q -> "block" ^ string_of_int q | Try b -> "try" ^ string_of_int b
    | Frame -> "frame" | Trial whole -> if whole then "trial to the end" else "trial" | Round (q, _, x, _) -> Printf.sprintf "round%d(%d)" q x in
  let eqs l = String.concat " " (List.map (fun (f, v) -> match fact_of_code f with
      | Made x -> Printf.sprintf "?%d=%d" x v | Owned (b, n) -> Printf.sprintf "own%d.%d=%d" b n v) l) in
  let res = function Some (Ok v) -> "ok " ^ string_of_int v | Some (Refused d) -> "refused " ^ string_of_int d | None -> "-" in
  let prog = function Ret _ -> "ret" | Ask _ -> "ask" | Tell (Made x, v, _) -> Printf.sprintf "tell ?%d=%d" x v | Tell _ -> "tell"
    | Check _ -> "check" | Put _ -> "put" | Attempt _ -> "attempt" in
  String.concat "\n" (
    List.map (fun g -> Printf.sprintf "  group %s up %s %s made %s main %s layer %s" (ints g.gid) (ints g.up) (kind g.kind) (ints g.made) (res g.main) (eqs g.layer)) m.groups
    @ List.map (fun t -> Printf.sprintf "  task in %s at %s: %s" (ints t.group_of) (ints t.place_of) (prog t.prog_of)) m.tasks
    @ [Printf.sprintf "  awaiting %d items %d aside %d" (List.length m.awaiting) (List.length m.items) (List.length m.aside)])
let debug_alike m1 next1 m2 next2 =
  let f = fingerprint ~log:false ~alike:true in
  let k1 = List.map f next1 and k2 = List.map f next2 in
  Printf.printf "ALIKE PAIR\nfirst:\n%s\nsecond:\n%s\n" (show_machine m1) (show_machine m2);
  List.iter2 (fun k m -> if not (List.mem k k2) then Printf.printf "only after the first:\n%s\n" (show_machine m)) k1 next1;
  List.iter2 (fun k m -> if not (List.mem k k1) then Printf.printf "only after the second:\n%s\n" (show_machine m)) k2 next2
let checking = ref (Sys.getenv_opt "CONFLUENCE" <> None)
let cap = ref 1_000_000
(* Every ending of every order, and whether the search was cut short. *)
let rec explore sys blocks order start = explore_with (lang sys) (lazy (show_sys sys)) sys blocks order start
and explore_with l name sys blocks order start =
  dumped := [];
  let m0 = Engine.conductor (List.map block_kind order) start (answered start) in
  let seen = Hashtbl.create 256 and ends = ref [] and cut = ref false and classes = Hashtbl.create 256 in
  (* of each machine visited, its fingerprint alike and those of the
     machines it steps to: what the check of local confluence reads *)
  let found = Hashtbl.create 256 in
  (* each machine's endings, verdicts and facts, the log left out *)
  let rec go ?k m depth =
    if depth > 2000 || Hashtbl.length seen >= !cap then (cut := true; [])
    else begin
      let k = match k with Some k -> k | None -> fingerprint m in
      match Hashtbl.find_opt seen k with
      | Some e -> e
      | None ->
        Hashtbl.add seen k [];
        check_invariants ~l name m;
        let next = enabled l m in
        let a = fingerprint ~log:false ~alike:true m in
        let kids = List.map (fun m' -> (fingerprint m', m')) next in
        let reached = match next with
          | [] -> let e = ending_of blocks m in if not (List.mem e !ends) then ends := e :: !ends;
                  let d = dump_ending blocks m in if not (List.mem d !dumped) then dumped := d :: !dumped;
                  [ { e with waited = []; clashes = []; classes = [] } ]
          | _ ->
              let reached = List.sort_uniq compare (List.concat_map (fun (k', m') -> go ~k:k' m' (depth + 1)) kids) in
              if !checking then begin
                check_confluence l sys m (List.map (fun (k', m') -> (m', Hashtbl.find_opt found k')) kids);
                check_settled l sys m end;
              reached in
        Hashtbl.replace found k (a, List.map (fun (k', m') -> match Hashtbl.find_opt found k' with
            | Some (a', _) -> a' | None -> fingerprint ~log:false ~alike:true m') kids);
        Hashtbl.replace seen k reached;
        (match Hashtbl.find_opt classes a with
         | None -> Hashtbl.add classes a (reached, m)
         | Some (before, m1) ->
             let runs, fails, first = !alike_steps in
             let ok = !cut || before = reached in
             if not ok && first = None && Sys.getenv_opt "ALIKE_DEBUG" <> None then debug_alike m1 [] m [];
             alike_steps := (runs + 1, (if ok then fails else fails + 1), (if ok || first <> None then first else Some (Lazy.force name))));
        reached
    end in
  ignore (go m0 0);
  (List.rev !ends, !cut, Hashtbl.length seen)

(* One order: the first step enabled each time. *)
let run_m sys blocks order start =
  let l = lang sys in
  let m0 = Engine.conductor (List.map block_kind order) start (answered start) in
  ending_of blocks (Engine.run l.improve l.final l.whole cells_of shape_of rebuild l.rule l.declare equate role_of before run_at to_end decided 100000 (fun _ -> 0) m0)

(* ------------------------------------------------------------ the criteria *)

type tally = { mutable runs : int; mutable fails : int; mutable first : string option }
let tally () = { runs = 0; fails = 0; first = None }
let note t ok m = t.runs <- t.runs + 1; if not ok then begin t.fails <- t.fails + 1; if t.first = None then t.first <- Some (Lazy.force m) end
let cf = tally ()
let cc = tally ()
let ch = tally ()
let c3 = tally () and c7w = tally () and c7c = tally () and c4 = tally () and c5 = tally () and c5a = tally ()
let cut = ref 0 and states = ref 0 and most = ref 0
let both = ref 0 and differ = ref 0 and first_diff = ref None and decides_open = ref 0 and leaves_open = ref 0

(* A block that checks q0 before it asks q2, written with the check after
   the ask: Design.v runs a check inline, where the machine runs it
   beside, so on such a program Design.v follows the text. *)
let check_after_ask = function
  | PAsk (QHole, PDefine (v, PCheckIn (0, a, PAsk (QRuledIn 2, ok, no)), k), n) ->
      Some (PAsk (QHole, PDefine (v, PAsk (QRuledIn 2, PCheckIn (0, a, ok), no), k), n))
  | _ -> None
let text_order = ref 0 and first_text = ref None
let stuck_rounds = ref 0 and first_stuck = ref None
let value_order = ref 0 and first_value = ref None
(* A program where the machine differs from Design.v by a variant chosen
   for it (B2): its difference is not counted. *)
let by_design = ref false


(* The blocks whose facts [sys]'s block [b] reads, by its program or by the
   rules of the questions it reaches. A file's blocks are the strongly
   connected parts of its mentions, each admitted after those it mentions
   (compiler/architecture.md, "A block"), so no two blocks read each
   other's facts: they would be one block. Two that do wait on each other,
   in Design.v as in the machine, and are left undecided. *)
let rec owned_read = function
  | PAsk ((QFinal (Own (c, _)) | QAtLeast (Own (c, _), _)), a, b) -> c :: owned_read a @ owned_read b
  | PAsk (_, a, b) | PAttempt (a, b, _) | PPut (_, a, b) | PDefine (_, a, b) | PSame (_, _, a, b) -> owned_read a @ owned_read b
  | PDefineOr (_, a, b, c) -> owned_read a @ owned_read b @ owned_read c
  | PTell (_, _, c) | PCheck (_, _, c) | PCheckIn (_, _, c) | PCheckAt (_, _, _, c) -> owned_read c
  | PRet _ | PRefuse _ | PGive _ | PRefuseOf _ -> []
let rec kinds_asked = function
  | PAsk ((QRuled k | QRuledIn k | QRuledAt (k, _)), a, b) -> k :: kinds_asked a @ kinds_asked b
  | PAsk (_, a, b) | PAttempt (a, b, _) | PPut (_, a, b) | PDefine (_, a, b) | PSame (_, _, a, b) -> kinds_asked a @ kinds_asked b
  | PDefineOr (_, a, b, c) -> kinds_asked a @ kinds_asked b @ kinds_asked c
  | PTell (_, _, c) -> kinds_asked c
  | PCheck (k, _, c) | PCheckIn (k, _, c) | PCheckAt (k, _, _, c) -> k :: kinds_asked c
  | PRet _ | PRefuse _ | PGive _ | PRefuseOf _ -> []
let blocks_read (sys : system) b =
  let rec reach seen = function
    | [] -> seen
    | k :: rest when List.mem k seen -> reach seen rest
    | k :: rest -> reach (k :: seen) ((match List.assoc_opt k sys with Some w -> kinds_asked w | None -> []) @ rest) in
  let kinds = reach [] [ block_kind b ] in
  List.filter (fun c -> c <> b) (List.concat_map (fun k -> match List.assoc_opt k sys with Some w -> owned_read w | None -> []) kinds)
let blocks_read_each_other sys = List.mem 1 (blocks_read sys 0) && List.mem 0 (blocks_read sys 1)

let check_system sys =
  let blocks = [0; 1] in
  by_codes := false;
  let ends, was_cut, n = explore sys blocks [0; 1] [] in
  dump_system sys was_cut;
  states := !states + n; most := max !most n;
  if n > 5000 && Sys.getenv_opt "BIG" <> None then Printf.printf "big %d: %s\n%!" n (show_sys sys);
  if was_cut then incr cut;
  match ends with
  | [] -> ()
  | e :: rest ->
      let all f = lazy (Printf.sprintf "%s\n      %s" (show_sys sys) (String.concat "\n      " (List.map show_ending (f ends)))) in
      note c3 (List.for_all (fun e' -> e'.verdicts = e.verdicts && e'.owned = e.owned) rest) (all Fun.id);
      note c7w (List.for_all (fun e' -> e'.waited = e.waited) rest) (all Fun.id);
      note c7c (List.for_all (fun e' -> e'.clashes = e.clashes) rest) (all Fun.id);
      note c5 (blocks_read_each_other sys || List.for_all (fun e -> List.for_all (fun (_, v) -> v <> Open) e.verdicts) ends) (all Fun.id);
      (* A *)
      (match run_a sys blocks [0; 1] [] with
       | Some a ->
           note c5a (blocks_read_each_other sys || List.for_all (fun (_, v) -> v <> Open) a.verdicts) (lazy (show_sys sys ^ "\n      " ^ show_ending a));
           List.iter2 (fun (_, va) (_, vm) ->
               match va, vm with
               | Open, Open -> ()
               | Open, _ -> incr decides_open
               | _, Open -> incr leaves_open
               | _ -> incr both;
                   if va <> vm && not !by_design then begin
                     (* where Design.v, the check written after the ask, gives what M gives *)
                     let follows_text = match check_after_ask (List.assoc (block_kind 0) sys) with
                       | Some w0 -> (match run_a ((block_kind 0, w0) :: List.remove_assoc (block_kind 0) sys) blocks [0; 1] [] with
                                     | Some a' -> a'.verdicts = e.verdicts | None -> false)
                       | None -> false in
                     (* where M refused a group as stuck that Design.v ran
                        on, and the block went on past the refusal: a round
                        whose run told a hole made outside it that nothing
                        entails, which Design.v runs again and forgets *)
                     let past_stuck = va = Refusal && (match vm with Answer _ -> true | _ -> false) && e.waited <> [] in
                     (* where two items of a later stage may be chosen: M
                        takes them in the language's order of their values,
                        Design.v in the order of the text *)
                     let items = List.sort_uniq compare (List.filter (fun k -> (declare k).stage > 0)
                                                           (List.concat_map (fun (_, w) -> kinds_asked w) sys)) in
                     let by_value = List.length items >= 2 in
                     if follows_text then begin
                       incr text_order;
                       if !first_text = None then
                         first_text := Some (Printf.sprintf "%s\n      A: %s\n      M: %s" (show_sys sys) (show_ending a) (show_ending e))
                     end else if past_stuck then begin
                       incr stuck_rounds;
                       if !first_stuck = None then
                         first_stuck := Some (Printf.sprintf "%s\n      A: %s\n      M: %s" (show_sys sys) (show_ending a) (show_ending e))
                     end else if by_value then begin
                       incr value_order;
                       if !first_value = None then
                         first_value := Some (Printf.sprintf "%s\n      A: %s\n      M: %s" (show_sys sys) (show_ending a) (show_ending e))
                     end else begin
                       incr differ;
                       if !first_diff = None then
                         first_diff := Some (Printf.sprintf "%s\n      A: %s\n      M: %s" (show_sys sys) (show_ending a) (show_ending e))
                     end
                   end) a.verdicts e.verdicts
       | None -> ());
      (* 4: block 0 alone, then with block 1's facts there, final *)
      let alone = run_m sys [0] [0] [] in
      if List.assoc 0 alone.verdicts <> Open then
        List.iter (fun extra ->
            let e' = run_m sys [0] [0] extra in
            note c4 (List.assoc 0 e'.verdicts = List.assoc 0 alone.verdicts)
              (lazy (Printf.sprintf "%s\n      alone: %s\n      with %s: %s" (show_sys sys) (show_ending alone) (show_facts extra) (show_ending e'))))
          [ [ (fact_code (Owned (block_key 1, 0)), 2) ]; [ (fact_code (Owned (block_key 1, 1)), 3) ] ]

let report () =
  let line name t =
    Printf.printf "  %-52s %9d runs, %7d failures\n" name t.runs t.fails;
    match t.first with Some m -> Printf.printf "    smallest: %s\n" m | None -> () in
  Printf.printf "\nM, every order: %d states in all, %d at most for one system, %d systems cut short\n" !states !most !cut;
  line "3 every order: same verdicts and facts" c3;
  line "4 another block's facts, final, change no answer" c4;
  line "5 no block left undecided" c5;
  line "7 what a stuck group waited on, alike in every order" c7w;
  line "7 the conflict a refused block met, alike in every order" c7c;
  (match !broken with
   | (runs, fails, first) ->
       Printf.printf "  %-52s %9d states, %5d failures\n" "the invariants the order theorems take" runs fails;
      Hashtbl.iter (fun k v -> Printf.printf "    broken: %s, first in %s\n" k v) broken_why;
       match first with Some m -> Printf.printf "    smallest: %s\n" m | None -> ());
  (match !confluence with
   | (0, _, _) -> ()
   | (pairs, fails, first) ->
       Printf.printf "  %-52s %9d pairs, %6d failures\n" "local confluence: two steps meet again" pairs fails;
       Array.iteri (fun k n -> if n > 0 then Printf.printf "    of them %d meet within %d steps each\n" n k) farther;
       if fails > 0 then
         Printf.printf "    of those, met within k steps each (k = 2..12, then more than 12): %s\n"
           (String.concat " " (List.map (fun k -> string_of_int farther.(k)) [2;3;4;5;6;7;8;9;10;11;12;13]));
       match first with Some m -> Printf.printf "    smallest: %s\n" m | None -> ());
  (match !alike_steps with
   | (0, _, _) -> ()
   | (pairs, fails, first) ->
       Printf.printf "  %-52s %9d pairs, %6d failures\n" "alike machines end alike" pairs fails;
       match first with Some m -> Printf.printf "    smallest: %s\n" m | None -> ());
  (match !stays with
   | (0, _, _) -> ()
   | (runs, fails, first) ->
       Printf.printf "  %-52s %9d steps, %6d failures (%d dropped by a group around it failing)\n"
         "a settled group stays settled under steps apart" runs fails !dropped_around;
       match first with Some m -> Printf.printf "    smallest: %s\n" m | None -> ());
  if Hashtbl.length classes > 0 then begin
    Printf.printf "\nclasses of pairs (kind, kind, groups): equal / one side / each / not met\n";
    let rows = Hashtbl.fold (fun k v acc -> (k, v) :: acc) classes [] in
    List.iter (fun ((a, b, rel), (c, f)) ->
        Printf.printf "| %s | %s | %s | %d | %d | %d | %d |\n" a b rel c.(0) c.(1) c.(2) c.(3);
        Array.iteri (fun w p -> match p with Some p -> Printf.printf "    way %d: %s\n" w p | None -> ()) f)
      (List.sort compare rows)
  end;
  Printf.printf "\nA:\n";
  line "5 no block left undecided" c5a;
  Printf.printf "\nA and M: both decide %d verdicts, %d differ; M decides %d A leaves undecided, leaves %d A decides\n"
    !both !differ !decides_open !leaves_open;
  Printf.printf "  and %d differ where Design.v follows the text: with the check written after the ask, it gives what M gives\n" !text_order;
  (match !first_text with Some m -> Printf.printf "  smallest: %s\n" m | None -> ());
  Printf.printf "  and %d differ where M refused as stuck what Design.v ran on, and the block went on past the refusal\n" !stuck_rounds;
  (match !first_stuck with Some m -> Printf.printf "  smallest: %s\n" m | None -> ());
  Printf.printf "  and %d differ where two items of a later stage may be chosen: M takes them in the language's order of their values\n" !value_order;
  (match !first_value with Some m -> Printf.printf "  smallest: %s\n" m | None -> ());
  match !first_diff with Some m -> Printf.printf "  smallest difference: %s\n" m | None -> ()

(* ------------------------------------------------------------ programs by hand *)

let ok v = PRet (Some v)
(* A block that makes a hole, puts it in slot 0, checks q0 and asks q2 on it. *)
let witness_block = PAsk (QHole, PDefine (Var 0, PCheckIn (0, Lit 0, PAsk (QRuledIn 2, PRet (Some 0), PRet None)), PRet (Some 0)), PRet (Some 9))
let bare_block = PAsk (QHole, PDefine (Var 0, PCheckIn (0, Lit 0, PAsk (QRuledIn 2, PRet (Some 1), PRet (Some 2))), PRet (Some 1)), PRet (Some 9))
let tell_coded v = PAsk (QValue, PTell (Coded 0, Lit v, PRet (Some 0)), PRet None)
(* Several questions asked at once (`Asks`, kernel-on-machine/threads.md),
   written with what Machine.v has: each question past the first is checked
   on a hole of its own in slot 0, and its rule tells the hole what it
   found; the asker asks the first itself, then reads each hole final.
   Every order of the steps is one schedule of it, the question run first
   on the asker's thread (work first) among them. *)
let asks_two first = PAsk (QHole, PDefine (Var 0, PCheckIn (0, Lit 0,
  PAsk (QRuled first, PAsk (QFinal (Cell 1), PTell (Own (0, 1), Var 0, ok 0), PRet None), PRet None)), PRet (Some 0)), PRet (Some 9))
(* One question in flight and nothing asked beside it. *)
let asks_one = PAsk (QHole, PDefine (Var 0, PCheckIn (0, Lit 0,
  PAsk (QFinal (Cell 0), PTell (Own (0, 1), Var 0, ok 0), PRet None)), PRet (Some 0)), PRet (Some 9))
(* The same two questions asked one after the other. *)
let asks_in_turn first = PAsk (QRuled first, PCheck (0, Lit 0, ok 0), PRet None)
let named : (string * system) list = [
  (* q5 reads the block's fact 0 that q0, the other question in flight,
     tells: answered in every order, though asked in turn it waits *)
  "Asks: two questions in flight, the first reads what the second tells",
  [ (block_kind 0, asks_two 5); (0, PTell (Own (0, 0), Lit 1, tell_coded 1));
    (5, PAsk (QAtLeast (Own (0, 0), Lit 1), ok 1, PRet None)); (block_kind 1, ok 0) ];
  "Asks: the same two asked in turn",
  [ (block_kind 0, asks_in_turn 5); (0, PTell (Own (0, 0), Lit 1, ok 0));
    (5, PAsk (QAtLeast (Own (0, 0), Lit 1), ok 1, PRet None)); (block_kind 1, ok 0) ];
  (* the question in flight meets a conflict: the block's try fails in
     every order, whatever the asker had done *)
  "Asks: the question in flight conflicts",
  [ (block_kind 0, asks_two 5); (0, PAsk (QValue, PTell (Coded 0, Lit 1, PTell (Coded 0, Lit 2, ok 0)), PRet None));
    (5, PTell (Own (0, 0), Lit 1, ok 1)); (block_kind 1, ok 0) ];
  (* the question in flight is refused: its rule tells the hole a code
     for it, and the asker reads it, in every order *)
  "Asks: the question in flight refused, the asker told so",
  [ (block_kind 0, asks_one); (0, PAsk (QRuled 5, PAsk (QValue, PTell (Coded 0, Lit 2, ok 0), PRet None), PAsk (QValue, PTell (Coded 0, Lit 1, ok 0), PRet None)));
    (5, PRefuse 3); (block_kind 1, ok 0) ];
  (* B1: a body that refuses with data 1, beside a check kept waiting
     outside it on block 1; the continuation keeps what it was given *)
  "B1: the refusal a continuation is given",
  [ (block_kind 0, PCheck (0, Lit 0, PAttempt (PRefuse 1, ok 0, PTell (Own (0, 0), Var 0, ok 1))));
    (0, PAsk (QFinal (Own (1, 0)), ok 0, ok 0));
    (block_kind 1, PTell (Own (1, 0), Lit 2, ok 0)) ];
  (* B2: inside an attempt, a tell of the block's fact that a check
     beside it tells the same value *)
  "B2: an outside fact told the same value",
  [ (block_kind 0, PCheck (0, Lit 0, PAttempt (PTell (Own (0, 0), Lit 1, ok 0), ok 1, ok 2)));
    (0, PTell (Own (0, 0), Lit 1, ok 0));
    (block_kind 1, ok 0) ];
  (* Found by the random search, seed 1: a block without a try waits on
     its own fact, which nothing can tell *)
  "a bare block waits on its own fact",
  [ (block_kind 0, ok 0); (block_kind 1, PAsk (QAtLeast (Own (1, 1), Lit 1), PRefuse 1, ok 1)); (bare, PRet None) ];
  (* Found by the random search, seed 1: a block reads a name's cell,
     which no step can tell *)
  "a block waits on a name",
  [ (block_kind 0, PAsk (QName, PAsk (QAtLeast (Cell 0, Lit 1), PRefuse 1, PRet None), PRet None)); (block_kind 1, ok 0) ];
  (* Pairs of steps that once did not meet, or a settled group that did
     not stay settled: each the smallest program found, on the commit
     that fixed it. *)
  "a round's tell, and a round kept beside it (layers: the join of what was told in each)",
  [ (block_kind 0, PAsk (QRuled 3, PTell (Own (0, 0), Var 0, PRet (Some 0)), PRet (Some 1)));
    (2, PTell (Own (0, 0), Lit 0, PRet (Some 0))); (0, PRet (Some 1)); (block_kind 1, ok 0) ];
  "a check of a round that fails, beside its frame's body answering (a refused frame goes on after it)",
  [ (block_kind 0, witness_block); (0, tell_coded 0);
    (2, PAsk (QRuledIn 2, PCheckIn (5, Var 0, PRet (Some 0)), PRet None));
    (5, PAsk (QValue, PAsk (QFinal (Coded 0), PRet (Some 1), PRet None), PRet None)); (block_kind 1, ok 0) ];
  "a round kept while its frame tells what its check waits on (a round is kept as it answers)",
  [ (block_kind 0, witness_block); (0, tell_coded 0);
    (2, PAsk (QRuledIn 2, PCheckIn (5, Var 0, PRet (Some 0)), PRet None));
    (5, PAsk (QValue, PAsk (QFinal (Coded 0), PRet (Some 0), PRet None), PRet None)); (block_kind 1, ok 0) ];
  "a round and its frame tell one hole two values, bare (a round meets its frame where it is kept)",
  [ (block_kind 0, bare_block); (bare, PRet None); (0, tell_coded 0);
    (2, PAsk (QValue, PTell (Coded 0, Lit 1, PRet (Some 0)), PRet None)); (block_kind 1, ok 0) ];
  "a round tells the hole what it assumes, beside a check that tells it 1, bare (the round-tell hypothesis)",
  [ (block_kind 0, bare_block); (bare, PRet None); (0, tell_coded 1);
    (2, PAsk (QRuledIn 2, PAsk (QValue, PTell (Coded 0, Var 1, PRet (Some 1)), PRet None), PRet None)); (block_kind 1, ok 0) ];
  (* B3: two later items that each fill the block's hole, given them in
     slot 0 of their scope: q1 takes 1 where it can, q4 needs 2. q4's
     check is first in the text and kept later, once own0.1 is final. *)
  "B3: two later items out of text order",
  [ (block_kind 0, PAsk (QHole, PDefine (Var 0, PCheckIn (0, Lit 0, PCheckIn (1, Lit 0, PTell (Own (0, 1), Lit 1, PTell (Own (0, 1), Lit 2, ok 0)))), ok 0), ok 9));
    (0, PAsk (QFinal (Own (0, 1)), PCheckIn (4, Lit 0, ok 0), ok 0));
    (1, PAsk (QValue, PAttempt (PTell (Coded 0, Lit 1, ok 0), ok 0,
                             PAttempt (PTell (Coded 1, Lit 2, ok 0), ok 0, PRet None)), PRet None));
    (4, PAsk (QValue, PAttempt (PTell (Coded 0, Lit 2, ok 0), ok 0, PRet None), PRet None));
    (block_kind 1, ok 0) ];
  (* The same, q1's check first in the text: the order B3 takes above *)
  "B3 mirrored: q1 first in the text",
  [ (block_kind 0, PAsk (QHole, PDefine (Var 0, PCheckIn (1, Lit 0, PCheckIn (0, Lit 0, PTell (Own (0, 1), Lit 1, PTell (Own (0, 1), Lit 2, ok 0)))), ok 0), ok 9));
    (0, PAsk (QFinal (Own (0, 1)), PCheckIn (4, Lit 0, ok 0), ok 0));
    (1, PAsk (QValue, PAttempt (PTell (Coded 0, Lit 1, ok 0), ok 0,
                             PAttempt (PTell (Coded 1, Lit 2, ok 0), ok 0, PRet None)), PRet None));
    (4, PAsk (QValue, PAttempt (PTell (Coded 0, Lit 2, ok 0), ok 0, PRet None), PRet None));
    (block_kind 1, ok 0) ];
  (* The two checks made by two tasks side by side: the order they are
     kept in follows the schedule *)
  "B3 by the schedule: the two items made side by side",
  [ (block_kind 0, PAsk (QHole, PDefine (Var 0, PCheckIn (0, Lit 0, PCheckIn (1, Lit 0, ok 0)), ok 0), ok 9));
    (0, PCheckIn (4, Lit 0, ok 0));
    (1, PAsk (QValue, PAttempt (PTell (Coded 0, Lit 1, ok 0), ok 0,
                             PAttempt (PTell (Coded 1, Lit 2, ok 0), ok 0, PRet None)), PRet None));
    (4, PAsk (QValue, PAttempt (PTell (Coded 0, Lit 2, ok 0), ok 0, PRet None), PRet None));
    (block_kind 1, ok 0) ];
  (* A frame with an attempt inside it blocked on the frame's fact, and an
     item whose trial tells it: the inner attempt then answers, and its
     continuation conflicts *)
  "a trial reaches an attempt open in its frame",
  [ (block_kind 0, PCheck (0, Lit 0, PCheck (1, Lit 0, ok 0)));
    (0, PAttempt (PAsk (QFinal (Own (0, 0)), ok 0, ok 9),
                  PAsk (QHole, PTell (Cell 0, Lit 1, PTell (Cell 0, Lit 2, ok 0)), ok 0), ok 0));
    (1, PAttempt (PTell (Own (0, 0), Lit 2, ok 0), ok 0, ok 1));
    (block_kind 1, ok 0) ];
  (* A block that reads another block's fact through an attempt, before
     that block has left: it waits, and is not refused as stuck *)
  "a block reads another's fact through an attempt",
  [ (block_kind 0, PCheck (0, Lit 0, PTell (Own (0, 1), Lit 1, PTell (Own (0, 1), Lit 2, PTell (Own (0, 0), Lit 2, ok 0)))));
    (0, PAsk (QFinal (Own (0, 1)), ok 0, ok 0));
    (block_kind 1, PAttempt (PAsk (QFinal (Own (0, 0)), ok 1, ok 2), PRet (Some 0), ok 3)) ];
  (* A block that fails, and a block waiting on its fact *)
  "a block waits on a block that failed",
  [ (block_kind 0, PAsk (QHole, PTell (Cell 0, Lit 1, PTell (Cell 0, Lit 2, ok 0)), ok 0));
    (block_kind 1, PAsk (QFinal (Own (0, 0)), ok 0, ok 1)) ];
  (* A trial kept while a check of its frame, on a fact a later item
     tells, still waits *)
  "a trial beside an unrelated check that waits",
  [ (block_kind 0, PCheck (0, Lit 0, PCheck (1, Lit 0, PCheck (4, Lit 0, ok 0))));
    (0, PAsk (QFinal (Own (0, 1)), ok 0, ok 0));
    (1, PAttempt (PTell (Own (0, 0), Lit 2, ok 0), ok 0, PRet None));
    (4, PTell (Own (0, 1), Lit 1, PTell (Own (0, 1), Lit 2, ok 0)));
    (block_kind 1, ok 0) ];
  (* A trial inside a trial: the inner one tells the block's fact, the
     outer one keeps it *)
  "a trial inside a trial",
  [ (block_kind 0, PCheck (1, Lit 0, PCheck (0, Lit 0, ok 0)));
    (0, PAsk (QFinal (Own (0, 0)), PTell (Own (0, 1), Var 0, ok 0), ok 1));
    (1, PAttempt (PAttempt (PTell (Own (0, 0), Lit 2, ok 0), PTell (Own (0, 1), Lit 1, ok 0), ok 5), ok 0, ok 1));
    (block_kind 1, ok 0) ];
  (* A trial opened in a round takes the round's body with it: the body
     answers its round only from the round itself, bare *)
  "a trial in a round takes the round's body, bare (an answer comes from its group)",
  [ (bare, PRet None);
    (block_kind 0, PAsk (QRuled 2, PTell (Own (0, 0), Var 0, ok 0), ok 1));
    (2, PCheck (1, Lit 0, PAsk (QFinal (Own (0, 1)), ok 0, ok 0)));
    (1, PAttempt (ok 0, ok 0, ok 0));
    (block_kind 1, ok 0) ];
  (* A trial opened in a bare block's group takes the block's question *)
  "a trial in a bare block takes its question (it leaves from the block's group)",
  [ (bare, PRet None);
    (block_kind 0, PCheck (1, Lit 0, ok 0));
    (1, PAttempt (PCheck (0, Lit 0, PAsk (QFinal (Own (0, 1)), ok 0, ok 0)), ok 0, ok 0));
    (0, PAttempt (ok 0, ok 0, ok 0));
    (block_kind 1, ok 0) ];
]

(* #1039's programs (rules/Reach.v over Machine.v at 5abf4e5c), in its
   own language: facts told once, none final. *)
let reach : (string * lang * int list) list =
  let join_eq _ a b = if a = b then Some a else None in
  let declare q = if q = block_kind 0 then decl ~assumed:0 0 else { (decl 0) with join_of = (fun _ _ -> None) } in
  let tried = Attempt (Ask (Final (Made 0), fun r -> Ret r), fun r -> Ret r) in
  [ "a question that asks itself makes a check (run_twice)",
    { improve = join_eq; final = (fun _ _ -> false); whole = (fun _ -> None); declare;
      rule = (fun q -> if q = block_kind 0 then Check (2, [], 0, Ret (Ok 1)) else tried) }, [0];
    "a block's question asks itself, and its try makes a hole (made_twice)",
    { improve = join_eq; final = (fun _ _ -> false); whole = (fun _ -> None); declare;
      rule = (fun _ -> Attempt (Ask (NewCell Hole, fun _ -> Ret (Ok 0)), fun _ -> Ret (Ok 1))) }, [0];
    "one block asked twice (two_tries)",
    { improve = join_eq; final = (fun _ _ -> false); whole = (fun _ -> None); declare = (fun _ -> { (decl 0) with join_of = (fun _ _ -> None) });
      rule = (fun _ -> tried) }, [0; 0] ]

(* #1039's witnesses over Machine.v (rules/Reach6.v, Reach7.v) and the
   round-tell hypothesis, in their own language: a hole's value joins 0
   with anything, and nothing is final; block 0 is question 10. *)
let witnesses : (string * lang * bool) list =
  let flat _ a b = if a = b then Some a else if a = 0 then Some b else if b = 0 then Some a else None in
  let plain = { law_of = One; join_of = (fun a b -> if a = b then Some a else None); passes = (fun _ -> true); assumed = None; stage = 0 } in
  let round = { plain with join_of = (fun a b -> note_codes ~bits:false a b; Some (max a b)); assumed = Some 0 } in
  let k = [ key_of (block_kind 0) [] ] in
  let in_try = cell_name Hole k [ 1; 0 ] and bare_hole = cell_name Hole k [ 0; 0 ] in
  let make rule = { improve = flat; final = (fun _ _ -> false); whole = (fun _ -> None); rule; declare = (fun q -> if q = 3 then round else plain) } in
  let body = Ask (NewCell Hole, fun _ -> Check (2, [], 0, Ask (Ruled (3, []), fun r -> Ret r))) in
  [ "Reach6: a round's check waits on its frame's hole, which a check beside tells",
    make (fun q -> match q with
        | 10 -> Attempt (body, fun r -> Ret r)
        | 2 -> Tell (Made in_try, 1, Ret (Ok 0))
        | 3 -> Ask (Ruled (3, []), fun r -> match r with Ok a -> Check (4, [], a, Ret (Ok 1)) | _ -> Ret r)
        | 4 -> Ask (AtLeast (Made in_try, 1), fun _ -> Ret (Ok 1))
        | _ -> Ret (Ok 0)), false;
    "Reach7: a round outside every try tells the hole a check beside tells",
    make (fun q -> match q with
        | 10 -> body | 2 -> Tell (Made bare_hole, 1, Ret (Ok 0)) | 3 -> Tell (Made bare_hole, 2, Ret (Ok 0)) | _ -> Ret (Ok 0)), false;
    "the round-tell hypothesis, outside every try",
    make (fun q -> match q with
        | 10 -> body | 2 -> Tell (Made bare_hole, 1, Ret (Ok 0))
        | 3 -> Ask (Ruled (3, []), fun r -> match r with Ok 0 -> Tell (Made bare_hole, 2, Ret (Ok 1)) | _ -> Ret (Ok 1))
        | _ -> Ret (Ok 0)), true;
    "the round-tell hypothesis, in a try",
    make (fun q -> match q with
        | 10 -> Attempt (body, fun r -> Ret r) | 2 -> Tell (Made in_try, 1, Ret (Ok 0))
        | 3 -> Ask (Ruled (3, []), fun r -> match r with Ok 0 -> Tell (Made in_try, 2, Ret (Ok 1)) | _ -> Ret (Ok 1))
        | _ -> Ret (Ok 0)), true;
    (* a question of a later stage that asks itself, checked by a try: its
       rule runs in a round and searches, so the round's trial opens inside
       it, by the try around it *)
    "a searching question that asks itself: its trial opens inside its round",
    { (make (fun q -> match q with
          | 10 -> Attempt (Check (5, [], 1, Ret (Ok 1)), fun r -> Ret r)
          | 5 -> Attempt (Ret (Ok 1), fun r -> Ret r)
          | _ -> Ret (Ok 0)))
      with declare = (fun q -> if q = 5 then { round with stage = 1 } else plain) }, false ]

(* Facts read whole (Machine.v): block 0's fact 0 is a set of bits that
   many rules add to, read whole; its fact 1 is told once. Block 0's rule
   is its try. Each program is run in every order. *)
type expected = Ends | Faults | Quasi
let freezing : (string * lang * expected) list =
  let b = block_key 0 in
  let set = fact_code (Owned (b, 0)) in
  let join f x y = if f = set then Some (x lor y) else if x = y then Some x else None in
  let base = decl 0 in
  let make ?(later = []) rule = { improve = join; final = (fun _ _ -> false); whole = (fun f -> if f = set then Some 0 else None); rule;
                                  declare = (fun q -> if List.mem q later then decl 1 else base) } in
  let tell n v k = Tell (Owned (b, n), v, k) in
  let adds k = Check (2, [], 0, Check (3, [], 0, Check (4, [], 0, k))) in
  let whole k = Ask (Final (Owned (b, 0)), k) in
  let writers q = match q with 2 -> tell 0 1 (Ret (Ok 0)) | 3 -> tell 0 2 (Ret (Ok 0)) | 4 -> tell 0 4 (Ret (Ok 0)) | _ -> Ret (Ok 0) in
  let try_ body = Attempt (body, fun r -> Ret r) in
  [ "a total read after three writers",
    make (fun q -> if q = 10 then try_ (adds (whole (fun r -> Ret r))) else writers q), Ends;
    "a write after the freeze that changes nothing",
    make (fun q -> if q = 10 then try_ (adds (whole (fun r -> tell 0 1 (Ret r)))) else writers q), Ends;
    "a write after the freeze that moves the total",
    make (fun q -> if q = 10 then try_ (adds (whole (fun r -> tell 0 8 (Ret r)))) else writers q), Faults;
    "a total told in attempts inside the try, each joined as it is kept",
    make (fun q -> if q = 10 then try_ (adds (whole (fun r -> Ret r))) else Attempt (writers q, fun r -> Ret r)), Ends;
    "a total told in an attempt that fails: it goes with the attempt",
    make (fun q -> if q = 10 then try_ (Attempt (tell 0 8 (Ret (Refused 1)), fun _ -> adds (whole (fun r -> Ret r)))) else writers q), Ends;
    "a total told in an attempt and read whole in it: the try freezes it without, and the keep moves it",
    make (fun q -> if q = 10 then try_ (Attempt (tell 0 1 (whole (fun r -> Ret r)), fun r -> Ret r)) else writers q), Faults;
    "a total read with nothing told: the value it starts from",
    make (fun q -> if q = 10 then try_ (whole (fun r -> Ret r)) else writers q), Ends;
    "a write after a freeze at the value it starts from that moves it",
    make (fun q -> if q = 10 then try_ (whole (fun r -> tell 0 8 (Ret r))) else writers q), Faults;
    "a write after the freeze, from a check the total wakes",
    make (fun q -> match q with
        | 10 -> try_ (adds (Check (5, [], 0, whole (fun r -> tell 1 1 (Ret r)))))
        | 5 -> Ask (AtLeast (Owned (b, 1), 1), fun _ -> tell 0 8 (Ret (Ok 0)))
        | q -> writers q), Faults;
    "a write after the freeze beside a conflict: faults where it goes first",
    make (fun q -> match q with
        | 10 -> try_ (adds (whole (fun r -> Check (5, [], 0, tell 0 8 (Ret r)))))
        | 5 -> tell 1 1 (tell 1 2 (Ret (Ok 0)))
        | q -> writers q), Quasi;
    "a trial reads whole the total of its frame and its own",
    make ~later:[ 6 ] (fun q -> match q with
        | 10 -> try_ (Check (2, [], 0, Check (6, [], 0, Ret (Ok 1))))
        | 6 -> Attempt (tell 0 2 (whole (fun r -> match r with Ok v -> tell 1 v (Ret r) | _ -> Ret r)), fun r -> Ret r)
        | q -> writers q), Ends;
    "a total read before a choice of its space, which waits for it: stuck",
    make ~later:[ 6 ] (fun q -> match q with
        | 10 -> try_ (Check (2, [], 0, Check (6, [], 0, whole (fun r -> Ret r))))
        | 6 -> tell 0 2 (Ret (Ok 0))
        | q -> writers q), Ends ]

(* ------------------------------------------------------------ holes as a store of equations *)

(* Programs of the holes' store (Machine.v, "the holes"), each run in every
   order of its steps. A block makes holes and gives them, as a term over
   them in slot 0 of its scope, to checks: each a task of its own, beside
   the others. The block then reads what it reads; its verdict is that
   answer, or a refusal.

   The programs are data (lang.ml), so the corpus holds them as it holds
   every system. Each is built at a depth of results: a hole or a value is
   a function of the depth where it is read, which names a result by its
   level, and a continuation is handed the level of the result it gets. *)
let list_ = 7 and pair = 8 and nat = 3 and bool = 4 and holds = 9
type built = int -> p
type named = int -> value
let at l : named = fun d -> Var (d - 1 - l)
let lit n : named = fun _ -> Lit n
let t h (args : named list) : named = fun d -> Term (h, List.map (fun a -> a d) args)
let lst x = t list_ [ x ]
let ask q (ok : named -> built) (no : named -> built) : built = fun d -> PAsk (q d, ok (at d) (d + 1), no (at d) (d + 1))
let ret (x : named) : built = fun d -> PGive (x d)
let retn n : built = fun _ -> PRet (Some n)
let refuse n : built = fun _ -> PRefuse n
let refuse_of (x : named) : built = fun d -> PRefuseOf (x d)
let same (a : named) (b : named) (yes : built) (no : built) : built = fun d -> PSame (a d, b d, yes d, no d)
let attempt (body : built) ok no : built = fun d -> PAttempt (body d, ok (at d) (d + 1), no (at d) (d + 1))
let define_or (x : named) (body : built) ok no : built = fun d -> PDefineOr (x d, body d, ok (at d) (d + 1), no (at d) (d + 1))
let check_at q l (k : built) : built = fun d -> PCheckAt (q, l, Lit 0, k d)
let tell (x : named) (v : named) (k : built) : built = fun d -> PTell (Named (x d), v d, k d)
let head (x : named) k = ask (fun d -> QFinal (Named (x d))) k refuse_of
let at_least (x : named) (v : named) k = ask (fun d -> QAtLeast (Named (x d), v d)) k (fun _ -> k (lit 0))
let ruled_at q l k no = ask (fun _ -> QRuledAt (q, l)) k no
(* Goes on once any of [xs] is filled; it says none. *)
let any_filled (xs : named list) (k : built) : built =
  ask (fun d -> QAnyFilled (List.map (fun x -> x d) xs)) (fun _ -> k) refuse_of
(* The value [x] is settled at, once nothing in the group that made it can
   move. *)
let settled_at (x : named) k = ask (fun d -> QSettled (x d)) k refuse_of
(* The value [x] is settled at, given to [k]; or, where no choice and no
   freeze is left and it leads to none, [open_]: "not proved". *)
let settled_or (x : named) k (open_ : built) = ask (fun d -> QSettled (x d)) k (fun _ -> open_)
(* What [x] leads to now, given to [filled]; or, where it is open,
   [open_]. *)
let as_it_is (x : named) (filled : named -> built) (open_ : built) : built =
  ask (fun d -> QAsItIs (x d)) filled (fun _ -> open_)
(* Every value of [x]'s class, past and future, each given to [body] as a
   run of its own; the reader goes on with [after]. *)
let each_value (x : named) (body : named -> built) (after : built) : built =
  ask (fun d -> QEach (x d)) body (fun _ -> after)
let rec holes n k = if n = 0 then k [] else ask (fun _ -> QHole) (fun h -> holes (n - 1) (fun hs -> k (h :: hs))) refuse_of
(* [x], a hole its maker decides, bound to [v] by its rule (Machine.v,
   `Decides`). *)
let decide (x : named) (v : named) (k : built) : built =
  ask (fun d -> QDecide (x d, v d)) (fun _ -> k) refuse_of
(* The hole description [k] of [xs] names (Machine.v, `Makes`). *)
let made k (xs : named list) (body : named -> built) : built =
  ask (fun d -> QMade (k, List.map (fun x -> x d) xs)) body refuse_of
(* The [n] holes given in slot 0 of the scope: the parts of the term there. *)
let given n (k : named list -> built) : built = fun d ->
  PAsk (QValue, k (List.init n (fun j d' -> Part (d' - 1 - d, j))) (d + 1), PRefuseOf (Var 0))
(* The head at a path: each head read, then its arguments read through
   holes of the reader's own, which a tell of the head over them binds. *)
let rec head_at x path k = match path with
  | [] -> head x k
  | i :: rest -> head x (fun h ->
      let go h' arity = if i >= arity then refuse 8 else holes arity (fun xs -> tell x (t h' xs) (head_at (List.nth xs i) rest k)) in
      same h (lit pair) (go pair 2) (same h (lit list_) (go list_ 1) (refuse 8)))
(* [n] holes given to the checks of [qs], then [last] on them. *)
let giving n qs last = holes n (fun hs ->
    define_or (t holds hs) (List.fold_right (fun q k -> check_at q 0 k) qs (last hs)) ret refuse_of)
(* The first three holes given, of those of a term of three or fewer: a
   rule names only as many as it is given. *)
let on k = given 3 (fun hs -> k (List.nth hs 0) (List.nth hs 1) (List.nth hs 2))
let four k = given 4 (fun hs -> k (List.nth hs 0) (List.nth hs 1) (List.nth hs 2) (List.nth hs 3))
(* A question that asks itself: its first run, from 0, and the next. *)
let round q first again = ruled_at q 0 (fun r -> same r (lit 0) first (again r)) refuse_of
let asks q k = ruled_at q 0 k refuse_of
(* q25 and q26 ask themselves, assuming 0; q30 is of stage 1: a rule of it
   opens trials (`declare`). *)
(* [Differs]: the endings part by the order, as a rule that reads a hole
   as it is and tells what it read makes them. *)
(* [Faults]: every order ends at a fault of the rules. *)
type holes_expect = Answers of int | Refuses | Differs | Faults
  (* [Classes (h, n)]: the answer [h], and the largest class Root holds
     at the end holds [n] values *)
  | Classes of int * int
  (* [Joined (off, on)]: what the program gives with the engine's
     imitation off and on (Machine.v, `imitating`), where a read of a
     class reads its imitation *)
  | Joined of holes_expect * holes_expect
  (* [Told e]: [e], where the program reads a hole as told (as it is, or
     each value as told), so what its store holds at the end follows the
     order, and two machines alike may end apart *)
  | Told of holes_expect
(* Argument [j] of the term [x] holds. *)
let part (x : named) j : named = fun d -> match x d with Var k -> Arg (k, j) | _ -> Lit 0
(* The parts of an imitation of [x] at the rigid head [h] of [arity]
   arguments: holes named by (x, h, i), the same in every run. *)
let rec parts_of x h arity i k =
  if i = arity then k [] else made 0 [ x; lit h; lit i ] (fun p -> parts_of x h arity (i + 1) (fun ps -> k (p :: ps)))
(* The imitation of [x]: every value of its class read, and one of a
   rigid head, List or Pair, tells [x] that head over its named parts. *)
let imitate x =
  each_value x (fun v ->
      same v (lst (part v 0)) (parts_of x list_ 1 0 (fun ps -> tell x (t list_ ps) (retn 0)))
        (same v (t pair [ part v 0; part v 1 ]) (parts_of x pair 2 0 (fun ps -> tell x (t pair ps) (retn 0))) (retn 0)))
    (retn 0)
(* A step that goes on through [x], told: its head read, and its parts
   named as its imitation names them; none where the head is not rigid. *)
let gone_through x (k : named list -> built) =
  head x (fun h -> same h (lit list_) (parts_of x list_ 1 0 k) (same h (lit pair) (parts_of x pair 2 0 k) (retn 0)))
let holes_programs : (string * (int * built) list * holes_expect) list =
  let eq f = on (fun a b c -> f a b c (retn 0)) in
  let nat = lit nat and bool = lit bool in
  let or_99 body = attempt body ret (fun _ -> retn 99) in
  (* A default: the hole [pick] names told [v] in a trial, given up where
     it does not fit. *)
  let default pick v = on (fun a b c -> attempt (tell (pick a b c) v (retn 0)) (fun _ -> retn 0) (fun _ -> retn 0)) in
  (* An attempt, checked beside another, that makes a hole, has [q]
     decide it, and reads its head; its check fails where it is refused. *)
  let member q = attempt (holes 1 (fun ps -> define_or (t holds ps) (check_at q 1 (head (List.nth ps 0) (fun _ -> retn 0))) ret refuse_of))
                   (fun _ -> retn 0) (fun _ -> retn 1) in
  [ "T1. a trial of a later stage decides ?a, made in its frame, and nothing else does",
    [ (10, giving 1 [ 24; 30 ] (fun _ -> retn 5));
      (24, on (fun a _ _ -> head a (fun h -> same h nat (retn 0) (refuse 3))));
      (30, on (fun a _ _ -> attempt (tell a nat (retn 0)) (fun _ -> retn 0) (fun _ -> retn 0))) ], Answers 5;
    "T2. a search of two trials: ?a = Bool is refused by a check of the frame, ?a = Nat is kept",
    [ (10, giving 1 [ 24; 30 ] (fun _ -> retn 5));
      (24, on (fun a _ _ -> head a (fun h -> same h nat (retn 0) (refuse 3))));
      (30, on (fun a _ _ -> attempt (tell a bool (retn 0)) (fun _ -> retn 0)
                 (fun _ -> attempt (tell a nat (retn 0)) (fun _ -> retn 0) (fun _ -> retn 0)))) ], Answers 5;
    "A1. an action posted twice in one group runs once there: ?a = List(Nat)",
    [ (10, giving 1 [ 60; 60 ] (fun hs -> head (List.nth hs 0) ret));
      (60, eq (fun a _ _ -> tell a (lst nat))) ], Answers list_;
    "A2. an action posted in the frame runs no more in an attempt inside it",
    [ (10, giving 1 [ 60 ] (fun hs -> or_99 (check_at 60 0 (head (List.nth hs 0) ret))));
      (60, eq (fun a _ _ -> tell a (lst nat))) ], Answers list_;
    "A3. an action posted in an attempt that fails is posted again in the frame",
    [ (10, giving 1 [] (fun hs ->
         attempt (check_at 60 0 (tell (List.nth hs 0) nat (retn 0)))
           (fun _ -> retn 1) (fun _ -> check_at 60 0 (head (List.nth hs 0) ret))));
      (60, eq (fun a _ _ -> tell a (lst nat))) ], Answers list_;
    "A4. the frame's action waits on ?b; an attempt binds ?b and posts it again, then the frame binds ?b",
    [ (10, giving 2 [ 61 ] (fun hs ->
         let a = List.nth hs 0 and b = List.nth hs 1 in
         let after = tell b nat (head a ret) in
         attempt (tell b nat (tell a (lst bool) (check_at 61 0 (retn 0)))) (fun _ -> after) (fun _ -> after)));
      (61, on (fun a b _ -> head b (fun h -> tell a (lst h) (retn 0)))) ], Answers list_;
    "A5. an action posted in an attempt, then in its frame while the attempt lives, runs in both, each run making a hole of its own",
    [ (10, giving 3 [ 24; 25 ] (fun hs ->
         let b = List.nth hs 1 and c = List.nth hs 2 in
         attempt (check_at 60 0 (tell b nat (head c (fun _ -> retn 0)))) (fun _ -> retn 1) (fun _ -> retn 2)));
      (24, on (fun _ b c -> head b (fun _ -> check_at 60 0 (tell c nat (retn 0)))));
      (25, eq (fun _ b _ -> tell b nat));
      (60, on (fun a _ _ -> holes 1 (fun hs -> tell a (lst (List.nth hs 0)) (retn 0)))) ], Answers 1;
    "E1. two equations of one group, each taken apart through a hole it makes: Thr(?x,Nat) = Thr(Nat,?x) and Thr(?u,Bool) = Thr(Bool,?u): ?x = Nat",
    [ (10, giving 4 [ 20; 21 ] (fun hs -> head (List.nth hs 2) ret));
      (20, four (fun a _ x _ -> tell a (t through [ x; nat ]) (tell a (t through [ nat; x ]) (retn 0))));
      (21, four (fun _ b _ u -> tell b (t through [ u; bool ]) (tell b (t through [ bool; u ]) (retn 0)))) ], Answers 3;
    "E2. an equation taken apart through a hole it makes, in an attempt and again in its frame while the attempt lives",
    [ (10, giving 2 [ 24 ] (fun hs ->
         let a = List.nth hs 0 and x = List.nth hs 1 in
         attempt (tell a (t through [ x; nat ]) (tell a (t through [ nat; x ]) (retn 0))) (fun _ -> head x ret) (fun _ -> retn 99)));
      (24, on (fun a x _ -> tell a (t through [ x; nat ]) (tell a (t through [ nat; x ]) (retn 0)))) ], Answers 3;
    "M1. two rules make the hole one description names, the element of ?a: one tells ?a = List(?e), the other ?e = Nat",
    [ (10, giving 1 [ 20; 21 ] (fun hs -> made 0 [ List.nth hs 0 ] (fun e -> head e ret)));
      (20, on (fun a _ _ -> made 0 [ a ] (fun e -> tell a (lst e) (retn 0))));
      (21, on (fun a _ _ -> made 0 [ a ] (fun e -> tell e nat (retn 0)))) ], Answers 3;
    "M2. a trial makes the hole its frame made, by the same description, and decides it",
    [ (10, giving 1 [ 30 ] (fun hs -> made 0 [ List.nth hs 0 ] (fun e -> head e ret)));
      (30, on (fun a _ _ -> attempt (made 0 [ a ] (fun e -> tell e nat (retn 0))) (fun _ -> retn 0) (fun _ -> retn 0))) ], Answers 3;
    "M3. a trial that made the hole and told it Bool is refused by a check of the frame; the next makes it again and tells Nat",
    [ (10, giving 1 [ 24; 30 ] (fun hs -> made 0 [ List.nth hs 0 ] (fun e -> head e ret)));
      (24, on (fun a _ _ -> made 0 [ a ] (fun e -> head e (fun h -> same h nat (retn 0) (refuse 3)))));
      (30, on (fun a _ _ -> attempt (made 0 [ a ] (fun e -> tell e bool (retn 0))) (fun _ -> retn 0)
                 (fun _ -> attempt (made 0 [ a ] (fun e -> tell e nat (retn 0))) (fun _ -> retn 0) (fun _ -> retn 0)))) ], Answers 3;
    "M4. an attempt makes the hole and tells it Nat while a check of its frame made it and waits on its head",
    [ (10, giving 1 [ 24 ] (fun hs -> let a = List.nth hs 0 in
         attempt (made 0 [ a ] (fun e -> tell e nat (retn 0))) (fun _ -> made 0 [ a ] (fun e -> head e ret)) (fun _ -> retn 99)));
      (24, on (fun a _ _ -> made 0 [ a ] (fun e -> head e (fun _ -> retn 0)))) ], Answers 3;
    "M5. two attempts beside each other make the hole and tell it Nat",
    [ (10, giving 1 [ 20; 21 ] (fun hs -> made 0 [ List.nth hs 0 ] (fun e -> head e ret)));
      (20, on (fun a _ _ -> attempt (made 0 [ a ] (fun e -> tell e nat (retn 0))) (fun _ -> retn 0) (fun _ -> retn 1)));
      (21, on (fun a _ _ -> attempt (made 0 [ a ] (fun e -> tell e nat (retn 0))) (fun _ -> retn 0) (fun _ -> retn 1))) ], Answers 3;
    "M6. two attempts beside each other make the hole and tell it Nat and Bool: a description that leaves out what tells two holes apart",
    [ (10, giving 1 [ 20; 21 ] (fun hs -> made 0 [ List.nth hs 0 ] (fun e -> head e ret)));
      (20, on (fun a _ _ -> attempt (made 0 [ a ] (fun e -> tell e nat (retn 0))) (fun _ -> retn 0) (fun _ -> retn 1)));
      (21, on (fun a _ _ -> attempt (made 0 [ a ] (fun e -> tell e bool (retn 0))) (fun _ -> retn 0) (fun _ -> retn 1))) ], Differs;
    "M7. two descriptions of one value make two holes: ?e = Nat and ?f = Bool",
    [ (10, giving 1 [ 20 ] (fun hs -> made 1 [ List.nth hs 0 ] (fun f -> head f ret)));
      (20, on (fun a _ _ -> made 0 [ a ] (fun e -> made 1 [ a ] (fun f -> tell e nat (tell f bool (retn 0)))))) ], Answers 4;
    "D1. a hole its maker decides (code 77), bound to Nat by its rule, read by another rule",
    [ (10, giving 1 [ 20 ] (fun hs -> made 3 [ List.nth hs 0 ] (fun d -> head d ret)));
      (20, on (fun a _ _ -> made 3 [ a ] (fun d -> decide d nat (retn 0)))) ], Answers 3;
    "D2. two rules bind a hole its maker decides to Nat and Bool: the rules' fault in every order",
    [ (10, giving 1 [ 20; 21 ] (fun hs -> made 3 [ List.nth hs 0 ] (fun d -> head d ret)));
      (20, on (fun a _ _ -> made 3 [ a ] (fun d -> decide d nat (retn 0))));
      (21, on (fun a _ _ -> made 3 [ a ] (fun d -> decide d bool (retn 0)))) ], Faults;
    "D3. ?b is told the decided hole, then List(Nat), and the hole's rule binds it to Nat: ?b is the hole, so the second tell is the rules' fault in every order",
    [ (10, giving 2 [ 20; 21 ] (fun hs -> made 3 [ List.nth hs 0 ] (fun d -> head d ret)));
      (20, on (fun a _ _ -> made 3 [ a ] (fun d -> decide d nat (retn 0))));
      (21, on (fun a b _ -> made 3 [ a ] (fun d -> tell b d (tell b (lst nat) (retn 0))))) ], Faults;
    "D4. a decided hole made and bound by one action posted in an attempt and again in its frame",
    [ (10, giving 1 [] (fun hs -> attempt (check_at 62 0 (retn 0)) (fun _ -> check_at 62 0 (made 3 [ List.nth hs 0 ] (fun d -> head d ret))) (fun _ -> retn 99)));
      (62, on (fun a _ _ -> made 3 [ a ] (fun d -> decide d nat (retn 0)))) ], Answers 3;
    "D5. a decided hole bound to next(3) and to 4, one number by the equation: two bindings, the rules' fault",
    [ (10, giving 1 [ 20; 21 ] (fun hs -> made 3 [ List.nth hs 0 ] (fun d -> head d ret)));
      (20, on (fun a _ _ -> made 3 [ a ] (fun d -> decide d (t next [ lit 3 ]) (retn 0))));
      (21, on (fun a _ _ -> made 3 [ a ] (fun d -> decide d (lit 4) (retn 0)))) ], Faults;
    "D6. two rules bind a decided hole to Nat alike: one binding",
    [ (10, giving 1 [ 20; 21 ] (fun hs -> made 3 [ List.nth hs 0 ] (fun d -> head d ret)));
      (20, on (fun a _ _ -> made 3 [ a ] (fun d -> decide d nat (retn 0))));
      (21, on (fun a _ _ -> made 3 [ a ] (fun d -> decide d nat (retn 0)))) ], Answers 3;
    "D7. a decided hole bound by its rule to ?b, which two rules tell next(3) and 4: ?b's class grows, the decided hole's binding does not",
    [ (10, giving 2 [ 20; 21; 22 ] (fun hs -> made 3 [ List.nth hs 0 ] (fun d -> settled_at d (fun r -> same r (t next [ lit 3 ]) (retn 1) (retn 2)))));
      (20, on (fun a b _ -> made 3 [ a ] (fun d -> decide d b (retn 0))));
      (21, on (fun _ b _ -> tell b (t next [ lit 3 ]) (retn 0)));
      (22, on (fun _ b _ -> tell b (lit 4) (retn 0))) ], Answers 1;
    "D8. a rule tells a decided hole a value: the rules' fault in every order",
    [ (10, giving 1 [ 20; 21 ] (fun hs -> made 3 [ List.nth hs 0 ] (fun d -> head d ret)));
      (20, on (fun a _ _ -> made 3 [ a ] (fun d -> decide d nat (retn 0))));
      (21, on (fun a _ _ -> made 3 [ a ] (fun d -> tell d nat (retn 0)))) ], Faults;
    "I1. two runs imitate a told hole ?h = List(Nat): each reads its head and tells ?h List of its part, the part named by what it is, (?h, List, 0): one hole, so ?h's class holds List(Nat) and one imitation",
    [ (10, giving 1 [ 20; 21; 22 ] (fun hs -> head (List.nth hs 0) ret));
      (20, on (fun a _ _ -> head a (fun hd -> made 0 [ a; hd; lit 0 ] (fun p -> tell a (lst p) (retn 0)))));
      (21, on (fun a _ _ -> head a (fun hd -> made 0 [ a; hd; lit 0 ] (fun p -> tell a (lst p) (retn 0)))));
      (22, eq (fun a _ _ -> tell a (lst nat))) ], Classes (list_, 2);
    "I2. the same, each run making a part of its own: ?h's class grows by one value for each run",
    [ (10, giving 1 [ 20; 21; 22 ] (fun hs -> head (List.nth hs 0) ret));
      (20, on (fun a _ _ -> head a (fun _ -> holes 1 (fun ps -> tell a (lst (List.nth ps 0)) (retn 0)))));
      (21, on (fun a _ _ -> head a (fun _ -> holes 1 (fun ps -> tell a (lst (List.nth ps 0)) (retn 0)))));
      (22, eq (fun a _ _ -> tell a (lst nat))) ], Classes (list_, 3);
    (* The imitation of a told hole (design.md, C.13): an action of each
       hole reads every value of its class, and a value of a rigid head,
       List or Pair, tells the hole that head over parts named (?h, head,
       i); a step that goes on through ?h reads its head and solves
       another hole by the part it names, never by a copy. *)
    "IMa. ?h = List(Nat), imitated: the part (?h, List, 0) is Nat",
    [ (10, giving 1 [ 20; 60 ] (fun hs -> made 0 [ List.nth hs 0; lit list_; lit 0 ] (fun p -> settled_at p (fun r -> same r nat (retn 1) (retn 2)))));
      (20, eq (fun a _ _ -> tell a (lst nat)));
      (60, on (fun a _ _ -> imitate a)) ], Answers 1;
    "IMc. ?h = List(Nat), imitated; a step reads ?h once told and tells ?d its part: ?d is Nat",
    [ (10, giving 2 [ 20; 22; 60 ] (fun hs -> settled_at (List.nth hs 1) (fun r -> same r nat (retn 1) (retn 2))));
      (20, eq (fun a _ _ -> tell a (lst nat)));
      (22, on (fun a b _ -> gone_through a (fun parts -> tell b (List.nth parts 0) (retn 0))));
      (60, on (fun a _ _ -> imitate a)) ], Answers 1;
    "IMd. ?h, which nothing tells, imitated beside a block that never reads it: the read of every value of its class waits for one, and the block's group is refused as stuck",
    [ (10, giving 1 [ 60 ] (fun _ -> retn 1));
      (60, on (fun a _ _ -> imitate a)) ], Refuses;
    "IM1x. ?d is ?h's part where a step reads ?h told, and ?h = List(?d) where it reads it open; ?h = List(Nat) beside, ?h not imitated: where the step reads ?h told, ?d is a part nothing tells, so the ending follows the order (imitated, every order ends alike: IM1)",
    [ (10, giving 2 [ 20; 22 ] (fun hs -> settled_or (List.nth hs 1) (fun r -> same r nat (retn 1) (retn 2)) (retn 3)));
      (20, eq (fun a _ _ -> tell a (lst nat)));
      (22, on (fun a b _ -> as_it_is a (fun _ -> gone_through a (fun parts -> tell b (List.nth parts 0) (retn 0))) (tell a (lst b) (retn 0)))) ], Differs;
    "IM2. ?h told next(3) and 4, one number and no rigid head: nothing is imitated, ?h settled at next(3)",
    [ (10, giving 1 [ 20; 21; 60 ] (fun hs -> settled_at (List.nth hs 0) (fun r -> same r (t next [ lit 3 ]) (retn 1) (retn 2))));
      (20, eq (fun a _ _ -> tell a (t next [ lit 3 ])));
      (21, eq (fun a _ _ -> tell a (lit 4)));
      (60, on (fun a _ _ -> imitate a)) ], Answers 1;
    "IM4. ?h = Pair(Nat, Bool), imitated; a step reads ?h once told and tells ?d its second part: ?d is Bool in every order",
    [ (10, giving 2 [ 20; 22; 60 ] (fun hs -> settled_at (List.nth hs 1) (fun r -> same r bool (retn 1) (retn 2))));
      (20, eq (fun a _ _ -> tell a (t pair [ nat; bool ])));
      (22, on (fun a b _ -> gone_through a (fun parts -> match parts with [ _; q ] -> tell b q (retn 0) | _ -> retn 0)));
      (60, on (fun a _ _ -> imitate a)) ], Answers 1;
    "S1. a hole told next(3) and 4, one number, is settled at the least of the two by their texts, next(3)",
    [ (10, giving 1 [ 20; 21 ] (fun hs -> settled_at (List.nth hs 0) (fun r -> same r (t next [ lit 3 ]) (retn 1) (retn 2))));
      (20, eq (fun a _ _ -> tell a (t next [ lit 3 ])));
      (21, eq (fun a _ _ -> tell a (lit 4))) ], Answers 1;
    "S4. ?a told Pair(next(3), Nat), Pair(4, Nat) and Pair(?c, Nat) beside each other: ?c is one with both numbers, settled at next(3) in every order",
    [ (10, giving 3 [ 20; 21; 22 ] (fun hs -> settled_at (List.nth hs 2) (fun r -> same r (t next [ lit 3 ]) (retn 1) (retn 2))));
      (20, eq (fun a _ _ -> tell a (t pair [ t next [ lit 3 ]; nat ])));
      (21, eq (fun a _ _ -> tell a (t pair [ lit 4; nat ])));
      (22, eq (fun a _ c -> tell a (t pair [ c; nat ]))) ], Answers 1;
    "S5. ?a told List(next(3)), ?b told List(4) and List(?c), then ?a = ?b: the two classes are one, and ?c is one with both numbers, next(3) in every order",
    [ (10, giving 3 [ 20; 21; 22; 23 ] (fun hs -> settled_at (List.nth hs 2) (fun r -> same r (t next [ lit 3 ]) (retn 1) (retn 2))));
      (20, eq (fun a _ _ -> tell a (lst (t next [ lit 3 ]))));
      (21, eq (fun _ b _ -> tell b (lst (lit 4))));
      (22, eq (fun _ b c -> tell b (lst c)));
      (23, eq (fun a b _ -> tell a b)) ], Answers 1;
    "S2. the same in an attempt, whose group settles the hole it made",
    [ (10, attempt (giving 1 [ 20; 21 ] (fun hs -> settled_at (List.nth hs 0) (fun r -> same r (t next [ lit 3 ]) (retn 1) (retn 2))))
             ret (fun _ -> retn 99));
      (20, eq (fun a _ _ -> tell a (t next [ lit 3 ])));
      (21, eq (fun a _ _ -> tell a (lit 4))) ], Answers 1;
    "S3. Pair(next(3), ?b) and Pair(4, Nat): the equation takes them apart, ?b = Nat, and ?a is settled at the first; with the join, at its imitation read through, Pair(next(3), Nat)",
    [ (10, giving 2 [ 20; 21 ] (fun hs -> let a = List.nth hs 0 and b = List.nth hs 1 in
         settled_at a (fun r -> same r (t pair [ t next [ lit 3 ]; (if !Codes.imitating then nat else b) ]) (head b ret) (retn 2))));
      (20, eq (fun a b _ -> tell a (t pair [ t next [ lit 3 ]; b ])));
      (21, eq (fun a _ _ -> tell a (t pair [ lit 4; nat ]))) ], Answers 3;
    "W1. a try's body reads ?a settled while a default of a later stage is still to choose: the try chooses it, then settles ?a at 4",
    [ (10, attempt (giving 1 [ 50 ] (fun hs -> settled_at (List.nth hs 0) (fun r -> same r (lit 4) (retn 1) (retn 2))))
             ret (fun _ -> retn 99));
      (50, eq (fun a _ _ -> tell a (lit 4))) ], Answers 1;
    "W2. the same in an attempt that is no try, the default telling 4 where the first stage told next(3): settled at next(3)",
    [ (10, holes 1 (fun _ -> attempt (giving 1 [ 20; 50 ] (fun hs ->
                                 settled_at (List.nth hs 0) (fun r -> same r (t next [ lit 3 ]) (retn 1) (retn 2))))
                               ret (fun _ -> retn 99)));
      (20, eq (fun a _ _ -> tell a (t next [ lit 3 ])));
      (50, eq (fun a _ _ -> tell a (lit 4))) ], Answers 1;
    (* The kind of a function type nobody wrote and the class of the type
       whose field it is: a cycle of two questions that each assume the
       least of themselves, 40 the class (0 ghost, 1 once, 2 many) and 41
       the kind (0 erased, 1 runs), which runs where the class is more
       than ghost. *)
    "K1. Holder: the field's class follows the kind, Second makes the type used once: the kind rises to runs, asked by the class first",
    [ (10, giving 1 [] (fun _ -> asks 40 (fun _ -> asks 41 ret)));
      (40, asks 41 (fun k -> same k (lit 0) (retn 1) (retn 1)));
      (41, asks 40 (fun c -> same c (lit 0) (retn 0) (retn 1))) ], Answers 1;
    "K1b. the same, the kind asked first",
    [ (10, giving 1 [] (fun _ -> asks 41 ret));
      (40, asks 41 (fun k -> same k (lit 0) (retn 1) (retn 1)));
      (41, asks 40 (fun c -> same c (lit 0) (retn 0) (retn 1))) ], Answers 1;
    "K2. no Second, and a field that runs makes the type many: the least that agrees, ghost and erased, not many and runs",
    [ (10, giving 1 [] (fun _ -> asks 40 (fun _ -> asks 41 ret)));
      (40, asks 41 (fun k -> same k (lit 0) (retn 0) (retn 2)));
      (41, asks 40 (fun c -> same c (lit 0) (retn 0) (retn 1))) ], Answers 0;
    "K2b. the same, the kind asked first",
    [ (10, giving 1 [] (fun _ -> asks 41 ret));
      (40, asks 41 (fun k -> same k (lit 0) (retn 0) (retn 2)));
      (41, asks 40 (fun c -> same c (lit 0) (retn 0) (retn 1))) ], Answers 0;
    "F1. a read of whether ?a or ?b is filled goes on once a producer fills ?b",
    [ (10, giving 2 [ 20 ] (fun hs -> any_filled hs (head (List.nth hs 1) ret)));
      (20, eq (fun _ b _ -> tell b nat)) ], Answers 3;
    "F2. a read of whether any of two holes nothing fills is filled: refused as stuck",
    [ (10, giving 2 [] (fun hs -> any_filled hs (retn 1))) ], Refuses;
    "1. two producers, ?a = List(?U) and ?a = List(Nat): ?U = Nat",
    [ (10, giving 2 [ 20; 21 ] (fun hs -> head (List.nth hs 1) ret));
      (20, eq (fun a u _ -> tell a (lst u))); (21, eq (fun a _ _ -> tell a (lst nat))) ], Answers 3;
    "1b. the same, the reader of ?U a check beside them",
    [ (10, giving 3 [ 22; 20; 21 ] (fun hs -> head (List.nth hs 2) ret));
      (20, eq (fun a u _ -> tell a (lst u))); (21, eq (fun a _ _ -> tell a (lst nat)));
      (22, on (fun _ u r -> head u (fun h -> tell r h (retn 0)))) ], Answers 3;
    "1c. the same, the reader of ?a: its head, List",
    [ (10, giving 2 [ 20; 21 ] (fun hs -> head (List.nth hs 0) ret));
      (20, eq (fun a u _ -> tell a (lst u))); (21, eq (fun a _ _ -> tell a (lst nat))) ], Answers list_;
    "2. a clash, ?a = List(?U) and ?a = Nat: refused",
    [ (10, giving 2 [ 20; 21 ] (fun hs -> head (List.nth hs 1) ret));
      (20, eq (fun a u _ -> tell a (lst u))); (21, eq (fun a _ _ -> tell a nat)) ], Refuses;
    "2b. a clash below the head, ?a = List(Bool) and ?a = List(Nat): refused",
    [ (10, giving 1 [ 20; 21 ] (fun hs -> head (List.nth hs 0) ret));
      (20, eq (fun a _ _ -> tell a (lst bool))); (21, eq (fun a _ _ -> tell a (lst nat))) ], Refuses;
    "3. a chain, ?a = ?b, ?b = ?c, ?c = Nat: ?a = Nat",
    [ (10, giving 3 [ 20; 21; 22 ] (fun hs -> head (List.nth hs 0) ret));
      (20, eq (fun a b _ -> tell a b)); (21, eq (fun _ b c -> tell b c)); (22, eq (fun _ _ c -> tell c nat)) ], Answers 3;
    "3b. a chain told the other way, ?b = ?a, ?c = ?b, Nat = ?c told as ?c = Nat",
    [ (10, giving 3 [ 20; 21; 22 ] (fun hs -> head (List.nth hs 0) ret));
      (20, eq (fun a b _ -> tell b a)); (21, eq (fun _ b c -> tell c b)); (22, eq (fun _ _ c -> tell c nat)) ], Answers 3;
    "4. a cycle, ?a = List(?b) and ?b = ?a: refused",
    [ (10, giving 2 [ 20; 21 ] (fun hs -> head (List.nth hs 0) ret));
      (20, eq (fun a b _ -> tell a (lst b))); (21, eq (fun a b _ -> tell b a)) ], Refuses;
    "4b. a cycle through three, ?a = List(?b), ?b = ?c, ?c = ?a: refused",
    [ (10, giving 3 [ 20; 21; 22 ] (fun hs -> head (List.nth hs 0) ret));
      (20, eq (fun a b _ -> tell a (lst b))); (21, eq (fun _ b c -> tell b c)); (22, eq (fun a _ c -> tell c a)) ], Refuses;
    "4c. a cycle of one, ?a = List(?a): refused",
    [ (10, giving 1 [ 20 ] (fun hs -> head (List.nth hs 0) ret)); (20, eq (fun a _ _ -> tell a (lst a))) ], Refuses;
    "5. a reader of the head of ?a.0 before anything is known, woken by ?a = List(?U), then ?U = Nat",
    [ (10, giving 3 [ 22; 20; 21 ] (fun hs -> head (List.nth hs 2) ret));
      (22, on (fun a _ r -> head_at a [ 0 ] (fun h -> tell r h (retn 0))));
      (20, eq (fun a u _ -> tell a (lst u))); (21, eq (fun _ u _ -> tell u nat)) ], Answers 3;
    "5b. the head of ?a.1, ?a = Pair(Bool, ?U), ?U = Nat",
    [ (10, giving 3 [ 22; 20; 21 ] (fun hs -> head (List.nth hs 2) ret));
      (22, on (fun a _ r -> head_at a [ 1 ] (fun h -> tell r h (retn 0))));
      (20, eq (fun a u _ -> tell a (t pair [ bool; u ]))); (21, eq (fun _ u _ -> tell u nat)) ], Answers 3;
    "5c. AtLeast ?a List(Nat): woken once the store entails it",
    [ (10, giving 3 [ 22; 20; 21 ] (fun hs -> head (List.nth hs 2) ret));
      (22, on (fun a _ r -> at_least a (lst nat) (fun _ -> tell r (lit 1) (retn 0))));
      (20, eq (fun a u _ -> tell a (lst u))); (21, eq (fun _ u _ -> tell u nat)) ], Answers 1;
    "7. a reducible part kept as the producer's hole: ?a = List(?r), ?r = f(?y), f(Bool) = Nat; ?a = List(Nat), ?y = Bool",
    [ (10, giving 3 [ 20; 21; 22; 23 ] (fun hs -> head (List.nth hs 1) ret));
      (20, eq (fun a r _ -> tell a (lst r)));
      (21, on (fun _ r y -> head y (fun h -> same h bool (tell r nat (retn 0)) (tell r bool (retn 0)))));
      (22, eq (fun a _ _ -> tell a (lst nat))); (23, eq (fun _ _ y -> tell y bool)) ], Answers 3;
    "7b. the same, ?y = Nat, so f(?y) = Bool: refused against List(Nat)",
    [ (10, giving 3 [ 20; 21; 22; 23 ] (fun hs -> head (List.nth hs 1) ret));
      (20, eq (fun a r _ -> tell a (lst r)));
      (21, on (fun _ r y -> head y (fun h -> same h bool (tell r nat (retn 0)) (tell r bool (retn 0)))));
      (22, eq (fun a _ _ -> tell a (lst nat))); (23, eq (fun _ _ y -> tell y nat)) ], Refuses;
    "6a. in an attempt, ?l made in it = List(?a) and = List(Nat): waits for ?a = Nat outside",
    [ (10, giving 1 [ 20 ] (fun hs -> let a = List.nth hs 0 in
       or_99 (holes 1 (fun ls -> let l = List.hd ls in tell l (lst a) (tell l (lst nat) (head a ret))))));
      (20, eq (fun a _ _ -> tell a nat)) ], Answers 3;
    "6b. the same, nothing told outside: the attempt is refused as stuck",
    [ (10, giving 1 [] (fun hs -> let a = List.nth hs 0 in
       or_99 (holes 1 (fun ls -> let l = List.hd ls in tell l (lst a) (tell l (lst nat) (head a ret)))))) ], Answers 99;
    "6c. the same, ?a = Bool outside: the attempt fails",
    [ (10, giving 1 [ 20 ] (fun hs -> let a = List.nth hs 0 in
       or_99 (holes 1 (fun ls -> let l = List.hd ls in tell l (lst a) (tell l (lst nat) (head a ret))))));
      (20, eq (fun a _ _ -> tell a bool)) ], Answers 99;
    "6d. a hole made in a kept attempt joins its frame: ?l = List(Nat) inside, ?a = ?l after",
    [ (10, giving 1 [] (fun hs -> let a = List.nth hs 0 in
       attempt (holes 1 (fun ls -> let l = List.hd ls in tell l (lst nat) (ret l)))
         (fun l -> tell a l (head_at a [ 0 ] ret)) (fun _ -> retn 99))) ], Answers 3;
    "6e. what a refused attempt bound goes with it: ?a = Bool inside, refused; ?a = Nat outside",
    [ (10, giving 1 [ 20 ] (fun hs -> let a = List.nth hs 0 in
       attempt (holes 1 (fun ls -> let l = List.hd ls in tell l (lst bool) (refuse 1)))
         (fun _ -> head a ret) (fun _ -> head a ret)));
      (20, eq (fun a _ _ -> tell a nat)) ], Answers 3;
    "6f. inside an attempt, ?a made outside = List(?l): the attempt is kept once ?a = List(Nat) outside entails it",
    [ (10, giving 1 [ 20 ] (fun hs -> let a = List.nth hs 0 in
       or_99 (holes 1 (fun ls -> let l = List.hd ls in tell a (lst l) (head l ret)))));
      (20, eq (fun a _ _ -> tell a (lst nat))) ], Answers 3;
    "6g. two producers side by side inside an attempt, on holes made in it",
    [ (10, or_99 (giving 2 [ 20; 21 ] (fun hs -> head (List.nth hs 1) ret)));
      (20, eq (fun a u _ -> tell a (lst u))); (21, eq (fun a _ _ -> tell a (lst nat))) ], Answers 3;
    "6h. two producers inside an attempt, on a hole made outside, nothing told outside: refused as stuck",
    [ (10, giving 2 [] (fun hs ->
       or_99 (define_or (t holds hs) (check_at 20 0 (check_at 21 0 (head (List.nth hs 1) ret))) ret refuse_of)));
      (20, eq (fun a u _ -> tell a (lst u))); (21, eq (fun a _ _ -> tell a (lst nat))) ], Answers 99;
    "6i. in an attempt, ?l = ?U (made outside) and ?l = Nat: neither alone binds ?U, both do; ?U = Nat outside",
    [ (10, giving 1 [ 20 ] (fun hs -> let u = List.nth hs 0 in
       or_99 (holes 1 (fun ls -> let l = List.hd ls in
                define_or (t holds [ l; u ]) (check_at 23 1 (tell l nat (head l ret))) ret refuse_of))));
      (20, eq (fun u _ _ -> tell u nat)); (23, eq (fun l u _ -> tell l u)) ], Answers 3;
    "6j. the same, nothing told outside: refused as stuck",
    [ (10, giving 1 [] (fun hs -> let u = List.nth hs 0 in
       or_99 (holes 1 (fun ls -> let l = List.hd ls in
                define_or (t holds [ l; u ]) (check_at 23 1 (tell l nat (head l ret))) ret refuse_of))));
      (23, eq (fun l u _ -> tell l u)) ], Answers 99;
    "6k. the same, ?U = Bool outside: the attempt fails",
    [ (10, giving 1 [ 20 ] (fun hs -> let u = List.nth hs 0 in
       or_99 (holes 1 (fun ls -> let l = List.hd ls in
                define_or (t holds [ l; u ]) (check_at 23 1 (tell l nat (head l ret))) ret refuse_of))));
      (20, eq (fun u _ _ -> tell u bool)); (23, eq (fun l u _ -> tell l u)) ], Answers 99;
    "6l. in an attempt, ?y = ?z and ?z = Nat; around, ?z = List(?y): the attempt fails, unequal or by a cycle as the order goes",
    [ (10, giving 2 [ 20 ] (fun hs -> let y = List.nth hs 0 and z = List.nth hs 1 in
       or_99 (tell y z (tell z nat (head y ret)))));
      (20, eq (fun y z _ -> tell z (lst y))) ], Answers 99;
    "8. ?w = ?z told in a frame that made ?z, read in a frame inside it; ?w = Nat outside",
    [ (10, holes 1 (fun ws -> let w = List.hd ws in
       define_or (t holds [ w ]) (check_at 23 0
         (attempt (holes 1 (fun zs -> tell w (List.hd zs) (or_99 (head w ret)))) ret (fun _ -> retn 98))) ret refuse_of));
      (23, eq (fun w _ _ -> tell w nat)) ], Answers 3;
    "8b. ?y = ?z and ?y = ?w told side by side in a frame that made ?z, ?y = ?w outside it, ?y read in a frame inside it; ?w = Nat outside",
    [ (10, holes 2 (fun hs -> let y = List.nth hs 0 and w = List.nth hs 1 in
       tell y w (define_or (t holds [ y; w ]) (check_at 23 0
         (attempt (holes 1 (fun zs -> let z = List.hd zs in
            define_or (t holds [ y; w; z ]) (check_at 21 1 (check_at 22 1 (or_99 (head y ret)))) ret refuse_of))
            ret (fun _ -> retn 98))) ret refuse_of)));
      (21, on (fun y _ z -> tell y z (retn 0))); (22, on (fun y w _ -> tell y w (retn 0))); (23, on (fun _ w _ -> tell w nat (retn 0))) ], Answers 3;
    "10. a trial tells ?a = List(Bool) of a hole made outside its frame, ?a = Nat beside the frame: the trial fails, the frame is kept",
    [ (10, giving 1 [ 20 ] (fun hs -> let a = List.nth hs 0 in
       or_99 (define_or (t holds [ a ]) (check_at 30 0 (retn 5)) ret refuse_of)));
      (20, eq (fun a _ _ -> tell a nat));
      (30, on (fun a _ _ -> attempt (tell a (lst bool) (retn 0)) (fun _ -> retn 0) (fun _ -> retn 0))) ], Answers 5;
    (* A question that asks itself (q25) runs in a round, which tells
       ?y = Bool of a hole made outside it and reads, through ?x = ?u, a
       hole of its own; its frame tells of ?u beside it. *)
    "9. a round's ?y = Bool, which its frame refutes by ?u = ?y and ?u = Nat beside it: refused, as Design.v refuses it",
    [ (10, giving 2 [ 20; 21 ] (fun _ -> asks 25 ret));
      (20, eq (fun u y _ -> tell u y)); (21, eq (fun u _ _ -> tell u nat));
      (25, round 25 (on (fun u y _ -> tell y bool (holes 1 (fun xs -> let x = List.hd xs in tell x u (head x ret))))) ret) ], Refuses;
    "9b. a round tells ?y = Bool of a hole made outside it that nothing else binds, and runs again: refused as stuck, since the store around never entails it; Design.v answers Bool",
    [ (10, giving 2 [] (fun hs -> ruled_at 25 0 (fun _ -> head (List.nth hs 1) ret) (fun _ -> head (List.nth hs 1) ret)));
      (25, asks 25 (fun _ -> on (fun _ y _ -> tell y bool (retn 4)))) ], Refuses;
    "9h. the same, and ?y = Bool beside the round: it runs again once the store around entails what it told, Bool",
    [ (10, giving 2 [ 21 ] (fun hs -> ruled_at 25 0 (fun _ -> head (List.nth hs 1) ret) (fun _ -> head (List.nth hs 1) ret)));
      (21, eq (fun _ y _ -> tell y bool));
      (25, asks 25 (fun _ -> on (fun _ y _ -> tell y bool (retn 4)))) ], Answers 4;
    "9c. a round's first run tells ?y = Bool of a hole made outside it, its second ?y = Nat: refused as stuck, the first run waiting for the store around; Design.v answers Nat",
    [ (10, giving 2 [] (fun hs -> ruled_at 25 0 (fun _ -> head (List.nth hs 1) ret) (fun _ -> head (List.nth hs 1) ret)));
      (25, round 25 (on (fun _ y _ -> tell y bool (retn 4))) (fun x -> on (fun _ y _ -> tell y nat (ret x)))) ], Refuses;
    "9g. the same, the first run reading ?y = Bool through ?x = ?y of its own ?x: refused as stuck; Design.v forgets the first run and answers Nat",
    [ (10, giving 2 [] (fun hs -> ruled_at 25 0 (fun _ -> head (List.nth hs 1) ret) (fun _ -> head (List.nth hs 1) ret)));
      (25, round 25 (on (fun _ y _ -> tell y bool (holes 1 (fun xs -> let x = List.hd xs in tell x y (head x ret)))))
             (fun x -> on (fun _ y _ -> tell y nat (ret x)))) ], Refuses;
    "9d. a first run tells ?x = ?u and ?x = Bool of its own ?x, which bind ?u, the second ?x = Nat of its own ?x at the same place: refused as stuck; Design.v keeps the round",
    [ (10, giving 2 [] (fun _ -> asks 25 ret));
      (25, round 25 (on (fun u _ _ -> holes 1 (fun xs -> let x = List.hd xs in tell x u (tell x bool (retn 4)))))
             (fun x -> holes 1 (fun xs -> tell (List.hd xs) nat (ret x)))) ], Refuses;
    "9e. the same, and ?u = Nat beside the round, which refutes what its first run told: refused",
    [ (10, giving 2 [ 21 ] (fun _ -> asks 25 ret));
      (21, eq (fun u _ _ -> tell u nat));
      (25, round 25 (on (fun u _ _ -> holes 1 (fun xs -> let x = List.hd xs in tell x u (tell x bool (retn 4)))))
             (fun x -> holes 1 (fun xs -> tell (List.hd xs) nat (ret x)))) ], Refuses;
    "9f. a round reads its own ?x through ?x = ?u, and ?u = Nat beside it: Nat, as in Design.v",
    [ (10, giving 2 [ 21 ] (fun _ -> asks 25 ret));
      (21, eq (fun u _ _ -> tell u nat));
      (25, asks 25 (fun _ -> on (fun u _ _ -> holes 1 (fun xs -> let x = List.hd xs in tell x u (head x ret))))) ], Answers 3;
    (* q26 asks itself too: a round inside q25's. Its read of ?x joins
       q25's layer, since ?x is made inside q25, and so sees ?y = Bool,
       which q25 told of a hole made outside it and does not answer for.
       Where the frame told ?y = ?w before ?w = Nat, ?w is Bool in what
       the read joins and the read holds; told the other way, it never
       does. *)
    "11. a round tells ?y = Bool, its frame ?y = ?w and ?w = Nat; a round inside it reads its own ?x = List(?w) at least List(Bool), which no read may see hold: refused",
    [ (10, giving 2 [ 20; 21 ] (fun _ -> asks 25 ret));
      (20, eq (fun y w _ -> tell y w)); (21, eq (fun _ w _ -> tell w nat));
      (25, round 25 (on (fun y _ _ -> tell y bool (ruled_at 26 0 ret (fun _ -> retn 0)))) ret);
      (26, round 26 (on (fun _ w _ -> holes 1 (fun xs -> let x = List.hd xs in
                     tell x (lst w) (at_least x (lst bool) (fun _ -> retn 1))))) ret) ], Refuses;
    "11b. the same, an attempt in place of the round inside: refused",
    [ (10, giving 2 [ 20; 21 ] (fun _ -> asks 25 ret));
      (20, eq (fun y w _ -> tell y w)); (21, eq (fun _ w _ -> tell w nat));
      (25, round 25 (on (fun y w _ -> tell y bool (attempt (holes 1 (fun xs -> let x = List.hd xs in
                     tell x (lst w) (at_least x (lst bool) (fun _ -> retn 1)))) ret (fun _ -> retn 0)))) ret) ], Refuses;
    (* A round whose own tells bind a hole made outside it only together:
       ?x = ?u and ?x = Bool, side by side, of its own ?x. It reads ?x at
       least Bool and answers what it assumed, so it is kept as it
       answers, and its frame holds ?u = Bool. A rule that made the
       second of the two tells wait for the store around would let the
       read through in one order and not the other. *)
    "12. a round tells ?x = ?u and ?x = Bool side by side, of its own ?x, reads ?x at least Bool and is kept: ?u = Bool",
    [ (10, giving 1 [] (fun hs -> ruled_at 25 0 (fun _ -> head (List.nth hs 0) ret) (fun _ -> head (List.nth hs 0) ret)));
      (25, round 25 (on (fun u _ _ -> holes 1 (fun xs -> let x = List.hd xs in
                     define_or (t holds [ x; u ]) (check_at 27 1 (check_at 28 1 (at_least x bool (fun _ -> retn 0)))) ret refuse_of))) ret);
      (27, on (fun x u _ -> tell x u (retn 0))); (28, on (fun x _ _ -> tell x bool (retn 0))) ], Answers 4;
    (* The barrier (Machine.v, `barrier_step`): a choice runs while a body
       waits, every decision of a block taken at its try, one a barrier.
       50 to 57 are of stage 1, 58 and 59 of stage 2; each tells a hole in
       a trial, given up where it does not fit. *)
    "C1. an attempt's body reads ?a with Final, and only a default of a later stage decides it: chosen while the body waits, Nat",
    [ (10, or_99 (giving 1 [ 50 ] (fun hs -> head (List.nth hs 0) ret)));
      (50, default (fun a _ _ -> a) nat) ], Answers 3;
    "C1b. the same in the try",
    [ (10, giving 1 [ 50 ] (fun hs -> head (List.nth hs 0) ret));
      (50, default (fun a _ _ -> a) nat) ], Answers 3;
    "C2. two defaults, each deciding through a rule the other's hole: ?a = Nat first, which makes ?b = Nat, and ?b = Bool is given up",
    [ (10, giving 2 [ 20; 21; 50; 51 ] (fun hs -> head (List.nth hs 1) ret));
      (20, on (fun a b _ -> head a (fun _ -> tell b nat (retn 0))));
      (21, on (fun a b _ -> head b (fun _ -> tell a nat (retn 0))));
      (50, default (fun a _ _ -> a) nat); (51, default (fun _ b _ -> b) bool) ], Answers 3;
    "C2b. the same where each default leads to a clash: both given up, refused as stuck",
    [ (10, giving 2 [ 20; 21; 50; 51 ] (fun hs -> head (List.nth hs 1) ret));
      (20, on (fun a b _ -> head a (fun _ -> tell b nat (retn 0))));
      (21, on (fun a b _ -> head b (fun _ -> tell a bool (retn 0))));
      (50, default (fun a _ _ -> a) nat); (51, default (fun _ b _ -> b) bool) ], Refuses;
    "C3. an attempt inside the try reads ?a, made outside it, which a default of the try decides: Nat",
    [ (10, giving 1 [ 50 ] (fun hs -> or_99 (head (List.nth hs 0) ret)));
      (50, default (fun a _ _ -> a) nat) ], Answers 3;
    "C3b. the default posted inside that attempt: its trial binds ?a there, which the store around never entails, refused as stuck",
    [ (10, giving 1 [] (fun hs -> or_99 (check_at 50 0 (head (List.nth hs 0) ret))));
      (50, default (fun a _ _ -> a) nat) ], Answers 99;
    "C3c. two attempts nested, the inner one reading ?a of the outer, which a default of the outer decides: Nat",
    [ (10, or_99 (giving 1 [ 50 ] (fun hs -> or_99 (head (List.nth hs 0) ret))));
      (50, default (fun a _ _ -> a) nat) ], Answers 3;
    "C4. inside an attempt, a read whether ?x, made there, or ?b, made outside, is filled, and ?b = Nat beside: suspended, not stable, until ?b is told: Nat",
    [ (10, giving 1 [ 20 ] (fun hs -> let b = List.nth hs 0 in
         or_99 (holes 1 (fun xs -> any_filled [ List.hd xs; b ] (head b ret)))));
      (20, eq (fun b _ _ -> tell b nat)) ], Answers 3;
    "C5. two members beside each other, each deciding a hole of its own by a default, the first of stage 2, the second of stage 1: the try's barrier takes the second first, and both stand",
    [ (10, giving 0 [ 22; 23 ] (fun _ -> retn 5));
      (22, member 58); (23, member 51);
      (58, default (fun p _ _ -> p) nat); (51, default (fun q _ _ -> q) bool) ], Answers 5;
    (* A rule that reads a hole as it is (Machine.v, `AsItIs`), as the
       unifier does: R1 and R3 tell only what the constraint they decide
       entails there, R2 and R4 what they read. *)
    "R1. ?b = ?a decided by reading ?a as it is: ?b told the value ?a leads to, or ?a itself where it is open; ?a = Nat beside: Nat in every order",
    [ (10, giving 2 [ 20; 22 ] (fun hs -> head (List.nth hs 1) ret));
      (20, eq (fun a _ _ -> tell a nat));
      (22, on (fun a b _ -> as_it_is a (fun v -> tell b v (retn 0)) (tell b a (retn 0)))) ], Answers 3;
    "R2. a rule tells ?c = Nat where it reads ?a filled, ?c = Bool where it reads it open, ?a = Nat beside: the ending follows the order",
    [ (10, giving 3 [ 20; 22 ] (fun hs -> head (List.nth hs 2) ret));
      (20, eq (fun a _ _ -> tell a nat));
      (22, on (fun a _ c -> as_it_is a (fun _ -> tell c nat (retn 0)) (tell c bool (retn 0)))) ], Differs;
    "R3. ?a = ?b = ?c decided by a rule that waits on any of ?a and ?b, reads both again as they are and tells the others what the filled one leads to; ?a = Nat and ?b = Nat beside: Nat",
    [ (10, giving 3 [ 20; 21; 23 ] (fun hs -> head (List.nth hs 2) ret));
      (20, eq (fun a _ _ -> tell a nat)); (21, eq (fun _ b _ -> tell b nat));
      (23, on (fun a b c -> any_filled [ a; b ]
                 (as_it_is a (fun v -> tell b v (tell c v (retn 0)))
                    (as_it_is b (fun w -> tell a w (tell c w (retn 0))) (retn 1))))) ], Answers 3;
    "R3b. the same, ?b = Bool beside: refused in every order",
    [ (10, giving 3 [ 20; 21; 23 ] (fun hs -> head (List.nth hs 2) ret));
      (20, eq (fun a _ _ -> tell a nat)); (21, eq (fun _ b _ -> tell b bool));
      (23, on (fun a b c -> any_filled [ a; b ]
                 (as_it_is a (fun v -> tell b v (tell c v (retn 0)))
                    (as_it_is b (fun w -> tell a w (tell c w (retn 0))) (retn 1))))) ], Refuses;
    "R4. a rule that waits on any of ?a and ?b tells which woke it, ?c = Nat for ?a and Bool for ?b, both filled beside: the ending follows the order",
    [ (10, giving 3 [ 20; 21; 23 ] (fun hs -> head (List.nth hs 2) ret));
      (20, eq (fun a _ _ -> tell a nat)); (21, eq (fun _ b _ -> tell b nat));
      (23, on (fun a b c -> any_filled [ a; b ]
                 (as_it_is a (fun _ -> tell c nat (retn 0)) (tell c bool (retn 0))))) ], Differs;
    (* The shape the unifier had: what a rule for ?a = List(?b) tells
       follows whether it reads ?a told. R5 solves ?a where it reads it
       open, and only compares its head where it reads it told, which
       tells nothing of ?b; R5b tells the solution whether or not ?a is
       told, and reads ?a only after. *)
    "R5. ?a = List(?b) solved where ?a reads open, its head compared where it reads told; ?a = List(Nat) beside: ?b is Nat where the rule read first, open where ?a was told first: the ending follows the order",
    [ (10, giving 3 [ 20; 22 ] (fun hs -> head (List.nth hs 1) ret));
      (20, eq (fun a _ _ -> tell a (lst nat)));
      (22, on (fun a b _ -> as_it_is a (fun _ -> head a (fun _ -> retn 0)) (tell a (lst b) (retn 0)))) ], Differs;
    "R5b. ?a = List(?b) solved whether ?a is told or not, and read only after; ?a = List(Nat) beside: Nat in every order",
    [ (10, giving 3 [ 20; 22 ] (fun hs -> head (List.nth hs 1) ret));
      (20, eq (fun a _ _ -> tell a (lst nat)));
      (22, on (fun a b _ -> tell a (lst b) (as_it_is a (fun _ -> retn 0) (retn 0)))) ], Answers 3;
    (* A read of every value of a hole's class (Machine.v, `Each`), as the
       unifier reads a told hole through: V1, V3 to V5 copy each value,
       V2 the value told first. *)
    "V1. ?a told next(3) and 4 beside, one number; a rule reads every value of ?a and tells ?b List of each: ?b settled at List(next(3)) in every order, though what ?b was told follows the order",
    [ (10, giving 3 [ 20; 21; 60 ] (fun hs -> settled_at (List.nth hs 1) (fun r -> same r (lst (t next [ lit 3 ])) (retn 1) (retn 2))));
      (20, eq (fun a _ _ -> tell a (t next [ lit 3 ])));
      (21, eq (fun a _ _ -> tell a (lit 4)));
      (60, on (fun a b _ -> each_value a (fun v -> tell b (lst v) (retn 0)) (retn 0))) ], Answers 1;
    "V2. the same where the rule waits on ?a and tells ?b List of the value ?a leads to, the one told first: the ending follows the order; with the join, ?b's part is read through to ?a's class, ?b settled at List(next(3)) in every order, though what ?b was told follows the order",
    [ (10, giving 3 [ 20; 21; 60 ] (fun hs -> settled_at (List.nth hs 1) (fun r -> same r (lst (t next [ lit 3 ])) (retn 1) (retn 2))));
      (20, eq (fun a _ _ -> tell a (t next [ lit 3 ])));
      (21, eq (fun a _ _ -> tell a (lit 4)));
      (60, on (fun a b _ -> any_filled [ a ] (as_it_is a (fun v -> tell b (lst v) (retn 0)) (retn 0)))) ], Joined (Differs, Told (Answers 1));
    "V3. ?a told 4 beside the read, next(3) in an attempt that is refused: the value joined in the attempt is taken up there and goes with it, ?b settled at List(4)",
    [ (10, giving 3 [ 21; 60 ] (fun hs -> let a = List.nth hs 0 and b = List.nth hs 1 in
         let after = settled_at b (fun r -> same r (lst (lit 4)) (retn 1) (retn 2)) in
         attempt (tell a (t next [ lit 3 ]) (refuse 7)) (fun _ -> after) (fun _ -> after)));
      (21, eq (fun a _ _ -> tell a (lit 4)));
      (60, on (fun a b _ -> each_value a (fun v -> tell b (lst v) (retn 0)) (retn 0))) ], Answers 1;
    "V4. the same, the attempt kept: ?b settled at List(next(3))",
    [ (10, giving 3 [ 21; 60 ] (fun hs -> let a = List.nth hs 0 and b = List.nth hs 1 in
         let after = settled_at b (fun r -> same r (lst (t next [ lit 3 ])) (retn 1) (retn 2)) in
         attempt (tell a (t next [ lit 3 ]) (retn 0)) (fun _ -> after) (fun _ -> after)));
      (21, eq (fun a _ _ -> tell a (lit 4)));
      (60, on (fun a b _ -> each_value a (fun v -> tell b (lst v) (retn 0)) (retn 0))) ], Answers 1;
    "V5. the read made in an attempt, ?a told next(3) and 4 in its frame: the attempt waits for ?a's first value as a final read of ?a would, then binds ?b, made outside it, which nothing around binds: refused as stuck, 99, in every order",
    [ (10, giving 3 [ 20; 21 ] (fun hs -> let b = List.nth hs 1 in
         attempt (check_at 60 0 (retn 0))
           (fun _ -> settled_at b (fun r -> same r (lst (t next [ lit 3 ])) (retn 1) (retn 2))) (fun _ -> retn 99)));
      (20, eq (fun a _ _ -> tell a (t next [ lit 3 ])));
      (21, eq (fun a _ _ -> tell a (lit 4)));
      (60, on (fun a b _ -> each_value a (fun v -> tell b (lst v) (retn 0)) (retn 0))) ], Answers 99;
    "V6. the read made in an attempt, ?a told 4 and ?b List(next(3)) in its frame: the attempt tells ?b List(4), which ?b's class takes, and is kept; ?b settled at List(next(3))",
    [ (10, giving 3 [ 21; 22 ] (fun hs -> let b = List.nth hs 1 in
         attempt (check_at 60 0 (retn 0))
           (fun _ -> settled_at b (fun r -> same r (lst (t next [ lit 3 ])) (retn 1) (retn 2))) (fun _ -> retn 99)));
      (21, eq (fun a _ _ -> tell a (lit 4)));
      (22, eq (fun _ b _ -> tell b (lst (t next [ lit 3 ]))));
      (60, on (fun a b _ -> each_value a (fun v -> tell b (lst v) (retn 0)) (retn 0))) ], Answers 1;
    (* "Not proved" (Machine.v, `reads_open`): a settled read of a hole
       that leads to no value answers that it is open, once no freeze is
       left. *)
    "N1. a decider reads ?n settled, which nothing tells: not proved, 2",
    [ (10, giving 1 [] (fun hs -> settled_or (List.nth hs 0) (fun _ -> retn 1) (retn 2))) ], Answers 2;
    "N2. a reader of ?a settled tells ?b what it read; a decider of ?b, open at the first freeze, reads it at the second: Nat",
    [ (10, giving 2 [ 20; 24 ] (fun hs -> settled_or (List.nth hs 1) ret (retn 2)));
      (20, eq (fun a _ _ -> tell a nat));
      (24, on (fun a b _ -> settled_at a (fun v -> tell b v (retn 0)))) ], Answers 3;
    (* A place that follows no order (Machine.v, `run_at`): an action
       posted twice runs at whichever poster posts it first, and its run
       stands at the place its value is given, whoever posted it. *)
    "P1. two rules beside each other post one action, whose run makes a default ?a = Nat; a default ?a = Bool stands between the two in the text: the run stands where its value is placed, Nat in every order",
    [ (10, giving 1 [ 22; 51; 23 ] (fun hs -> head (List.nth hs 0) ret));
      (22, check_at 60 0 (retn 0)); (23, check_at 60 0 (retn 0));
      (60, check_at 50 0 (retn 0));
      (50, default (fun a _ _ -> a) nat); (51, default (fun a _ _ -> a) bool) ], Answers 3;
    (* A trial that holds to the end of its frame (Machine.v, `to_end`):
       p: P(?x) = _ and q: Q(?x) = _, with h1: P(1), h2: P(2) and k: Q(2);
       p tries h1 then h2, q tries k, each a hypothesis whose trial holds
       to the end (52, 53) or one kept at once (50, 51). *)
    "H1. hypotheses tried to the end: p takes h1, q finds nothing, so p's trial fails and p takes h2, which q's k fits: ?x = 2",
    [ (10, giving 1 [ 52; 53 ] (fun hs -> head (List.nth hs 0) ret));
      (52, on (fun a _ _ -> attempt (tell a (lit 1) (retn 0)) (fun _ -> retn 0)
                 (fun _ -> attempt (tell a (lit 2) (retn 0)) (fun _ -> retn 0) (fun _ -> refuse 1))));
      (53, on (fun a _ _ -> attempt (tell a (lit 2) (retn 0)) (fun _ -> retn 0) (fun _ -> refuse 1))) ], Answers 2;
    "H1b. the same, each trial kept once its body has answered: p keeps h1, q finds nothing, refused",
    [ (10, giving 1 [ 50; 51 ] (fun hs -> head (List.nth hs 0) ret));
      (50, on (fun a _ _ -> attempt (tell a (lit 1) (retn 0)) (fun _ -> retn 0)
                 (fun _ -> attempt (tell a (lit 2) (retn 0)) (fun _ -> retn 0) (fun _ -> refuse 1))));
      (51, on (fun a _ _ -> attempt (tell a (lit 2) (retn 0)) (fun _ -> retn 0) (fun _ -> refuse 1))) ], Refuses;
    "C6. a default's trial waits on ?b; inside it a second's trial wakes an attempt's body by ?a = Nat, then clashes: the body answers its attempt only from it, so it is as if the second never ran, refused as stuck",
    [ (10, giving 2 [ 50; 51 ] (fun hs -> or_99 (head (List.nth hs 0) ret)));
      (50, on (fun _ b _ -> attempt (head b (fun _ -> retn 0)) (fun _ -> retn 0) (fun _ -> retn 0)));
      (51, on (fun a _ _ -> attempt (tell a nat (tell a bool (retn 0))) (fun _ -> retn 0) (fun _ -> retn 0))) ], Answers 99;
  ]

(* The imitation in the join (design.md, C.13; Machine.v, `told_value`):
   the engine tells a hole told a value of a rigid head that head over
   its named parts first, and takes the value apart against it in the
   same step. A hole's lead is then its imitation, the same in every
   order, so a step that reads the lead takes a part that is a hole,
   never a copy. [./run.sh wide join] runs them with the join on. *)
let join_programs : (string * (int * built) list * holes_expect) list =
  let nat = lit nat and bool = lit bool in
  [
    "IMJ1. ?d is the part of ?h's lead where a step reads ?h told, and ?h = List(?d) where it reads it open; ?h = List(Nat) beside: ?d is Nat in every order",
    [ (10, giving 2 [ 20; 22 ] (fun hs -> settled_at (List.nth hs 1) (fun r -> same r nat (retn 1) (retn 2))));
      (20, on (fun a _ _ -> tell a (t list_ [ nat ]) (retn 0)));
      (22, on (fun a b _ -> as_it_is a (fun v -> tell b (part v 0) (retn 0)) (tell a (t list_ [ b ]) (retn 0)))) ], Told (Answers 1);
    "IMJ2. ?h told next(3) and 4, no rigid head: nothing is imitated, ?h settled at next(3)",
    [ (10, giving 1 [ 20; 21 ] (fun hs -> settled_at (List.nth hs 0) (fun r -> same r (t next [ lit 3 ]) (retn 1) (retn 2))));
      (20, on (fun a _ _ -> tell a (t next [ lit 3 ]) (retn 0)));
      (21, on (fun a _ _ -> tell a (lit 4) (retn 0))) ], Answers 1;
    "IMJ3. ?h told List(next(3)) and List(4); a step reads ?h's lead once told and tells ?d its part: ?d settled at next(3) in every order",
    [ (10, giving 2 [ 20; 21; 22 ] (fun hs -> settled_at (List.nth hs 1) (fun r -> same r (t next [ lit 3 ]) (retn 1) (retn 2))));
      (20, on (fun a _ _ -> tell a (t list_ [ t next [ lit 3 ] ]) (retn 0)));
      (21, on (fun a _ _ -> tell a (t list_ [ lit 4 ]) (retn 0)));
      (22, on (fun a b _ -> head a (fun _ -> as_it_is a (fun v -> tell b (part v 0) (retn 0)) (retn 0)))) ], Answers 1;
    "IMJ4. ?h = Pair(?c, ?d) where a step reads ?h open, ?d the second part of its lead where it reads it told; ?h = Pair(Nat, Bool) beside: ?d is Bool in every order",
    [ (10, giving 3 [ 20; 22 ] (fun hs -> settled_at (List.nth hs 1) (fun r -> same r bool (retn 1) (retn 2))));
      (20, on (fun a _ _ -> tell a (t pair [ nat; bool ]) (retn 0)));
      (22, on (fun a b c -> as_it_is a (fun v -> tell b (part v 1) (retn 0)) (tell a (t pair [ c; b ]) (retn 0)))) ], Told (Answers 1);
    "IMJd. ?h, which nothing tells, beside a block that never reads it: nothing waits on it, the block answers",
    [ (10, giving 1 [] (fun _ -> retn 1)) ], Answers 1;
  ]

(* The imitation's programs too large for the quick check's share: a
   class of two values (IMb, IM3), and a step whose path follows the
   order (IM1, whose four pairs that do not meet are its read of ?h as it
   is, as R4's are). [./run.sh wide imitation] runs them. *)
let imitation_programs : (string * (int * built) list * holes_expect) list =
  let eq f = on (fun a b c -> f a b c (retn 0)) in
  let nat = lit nat in
  [
    "IMb. ?h = List(?d) and List(Nat), imitated: ?d is Nat",
    [ (10, giving 2 [ 20; 22; 60 ] (fun hs -> settled_at (List.nth hs 1) (fun r -> same r nat (retn 1) (retn 2))));
      (20, eq (fun a _ _ -> tell a (lst nat)));
      (22, on (fun a b _ -> tell a (lst b) (retn 0)));
      (60, on (fun a _ _ -> imitate a)) ], Answers 1;
    "IM1. ?d is ?h's part where a step reads ?h told, and ?h = List(?d) where it reads it open; ?h = List(Nat) beside, ?h imitated: ?d is Nat in every order",
    [ (10, giving 2 [ 20; 22; 60 ] (fun hs -> settled_at (List.nth hs 1) (fun r -> same r nat (retn 1) (retn 2))));
      (20, eq (fun a _ _ -> tell a (lst nat)));
      (22, on (fun a b _ -> as_it_is a (fun _ -> gone_through a (fun parts -> tell b (List.nth parts 0) (retn 0))) (tell a (lst b) (retn 0))));
      (60, on (fun a _ _ -> imitate a)) ], Answers 1;
    "IM3. ?h told List(next(3)) and List(4): one imitation, its part (?h, List, 0) one with both numbers, settled at next(3) in every order",
    [ (10, giving 1 [ 20; 21; 60 ] (fun hs -> made 0 [ List.nth hs 0; lit list_; lit 0 ] (fun p -> settled_at p (fun r -> same r (t next [ lit 3 ]) (retn 1) (retn 2)))));
      (20, eq (fun a _ _ -> tell a (lst (t next [ lit 3 ]))));
      (21, eq (fun a _ _ -> tell a (lst (lit 4))));
      (60, on (fun a _ _ -> imitate a)) ], Answers 1;
  ]

(* Random programs of the holes' store: three holes, two or three
   producers beside each other, each telling one or two equations of
   atoms, List, Pair and the holes; the block reads the head of one hole.
   The verdict expected is an independent unifier's (below), over all
   the equations at once: a clash or a cycle refuses, a hole left unbound
   is refused as stuck. With an attempt, a fourth hole is made in it,
   producers inside it tell equations of all four, and its body reads a
   head: no verdict is expected but the same in every order. *)
type spec = Hole_ of int | Atom of int | List_ of spec | Pair_ of spec * spec
let rec build hs = function
  | Hole_ i -> List.nth hs i | Atom n -> lit n
  | List_ s -> lst (build hs s) | Pair_ (a, b) -> t pair [ build hs a; build hs b ]
let rec show_spec = function
  | Hole_ i -> "?" ^ String.make 1 (Char.chr (97 + i)) | Atom n -> if n = nat then "Nat" else "Bool"
  | List_ s -> "List(" ^ show_spec s ^ ")" | Pair_ (a, b) -> "Pair(" ^ show_spec a ^ "," ^ show_spec b ^ ")"
let rec random_spec st holes depth =
  match Random.State.int st (if depth = 0 then 2 else 4) with
  | 0 -> Hole_ (Random.State.int st holes)
  | 1 -> Atom (if Random.State.bool st then nat else bool)
  | 2 -> List_ (random_spec st holes (depth - 1))
  | _ -> Pair_ (random_spec st holes (depth - 1), random_spec st holes (depth - 1))
(* The unifier the verdict is checked against: a substitution of hole
   indices, built one equation at a time, with the occurs check. *)
let reference_head eqs target =
  let s = Hashtbl.create 8 in
  let rec walk = function Hole_ i -> (match Hashtbl.find_opt s i with Some x -> walk x | None -> Hole_ i) | x -> x in
  let rec occurs i x = match walk x with Hole_ j -> i = j | Atom _ -> false | List_ a -> occurs i a | Pair_ (a, b) -> occurs i a || occurs i b in
  let rec unify a b = match walk a, walk b with
    | Hole_ i, Hole_ j when i = j -> true
    | Hole_ i, y | y, Hole_ i -> if occurs i y then false else (Hashtbl.replace s i y; true)
    | Atom m, Atom n -> m = n
    | List_ x, List_ y -> unify x y
    | Pair_ (x1, x2), Pair_ (y1, y2) -> unify x1 y1 && unify x2 y2
    | _ -> false in
  if not (List.for_all (fun (i, x) -> unify (Hole_ i) x) eqs) then Refuses
  else match walk (Hole_ target) with Hole_ _ -> Refuses | Atom n -> Answers n | List_ _ -> Answers list_ | Pair_ _ -> Answers pair
let tells hs eqs k = List.fold_right (fun (i, x) k -> tell (List.nth hs i) (build hs x) k) eqs k
let random_holes st inner =
  let outer = 3 and all = if inner then 4 else 3 in
  let eqs_of n = List.init (1 + Random.State.int st 2) (fun _ -> (Random.State.int st n, random_spec st n 2)) in
  let producers n = List.init 2 (fun _ -> eqs_of n) in
  let out = producers outer in
  let rules = List.mapi (fun i eqs -> (20 + i, given outer (fun hs -> tells hs eqs (retn 0)))) out in
  let show ps = String.concat " | " (List.map (fun eqs -> String.concat ", " (List.map (fun (i, x) -> show_spec (Hole_ i) ^ " = " ^ show_spec x) eqs)) ps) in
  if not inner then begin
    let target = Random.State.int st outer in
    let name = Printf.sprintf "beside: %s; read %s" (show out) (show_spec (Hole_ target)) in
    (name, (10, giving outer (List.map fst rules) (fun hs -> head (List.nth hs target) ret)) :: rules,
     Some (reference_head (List.concat out) target))
  end else begin
    let ins = producers all in
    let inner_rules = List.mapi (fun i eqs -> (30 + i, given all (fun hs -> tells hs eqs (retn 0)))) ins in
    let target = Random.State.int st all in
    let name = Printf.sprintf "outside: %s; in an attempt: %s; read %s" (show out) (show ins) (show_spec (Hole_ target)) in
    let body hs = attempt (holes 1 (fun ls -> let hs' = hs @ ls in
        define_or (t holds hs') (List.fold_right (fun (q, _) k -> check_at q 1 k) inner_rules (head (List.nth hs' target) ret))
          ret refuse_of)) ret (fun _ -> retn 99) in
    (name, (10, giving outer (List.map fst rules) body) :: rules @ inner_rules, None)
  end

(* Random programs whose attempt's body reads a hole settled while
   defaults of a later stage are still to choose: producers in the
   attempt, of the first stage or the later one, tell holes values among
   Nat, Bool, next(Nat) (which is Bool), List and Pair; the body reads the
   hole settled and answers which value it is. *)
let random_totals st =
  let n = 3 in
  let rec spec depth = match Random.State.int st (if depth = 0 then 4 else 6) with
    | 0 -> Hole_ (Random.State.int st n) | 1 -> Atom nat | 2 -> Atom bool | 3 -> Atom 99
    | 4 -> List_ (spec (depth - 1)) | _ -> Pair_ (spec (depth - 1), spec (depth - 1)) in
  let rec built hs = function
    | Atom 99 -> t next [ lit nat ] | Hole_ i -> List.nth hs i | Atom k -> lit k
    | List_ x -> lst (built hs x) | Pair_ (a, b) -> t pair [ built hs a; built hs b ] in
  let rec shown = function Atom 99 -> "next(Nat)" | Hole_ i -> show_spec (Hole_ i) | Atom k -> show_spec (Atom k)
    | List_ x -> "List(" ^ shown x ^ ")" | Pair_ (a, b) -> "Pair(" ^ shown a ^ "," ^ shown b ^ ")" in
  let producers = List.init (2 + Random.State.int st 2) (fun _ ->
      (Random.State.bool st, List.init (1 + Random.State.int st 2) (fun _ -> (Random.State.int st n, spec 2)))) in
  let rules = List.mapi (fun i (later, eqs) ->
      ((if later then 50 else 20) + i,
       given n (fun hs -> List.fold_right (fun (j, x) k -> tell (List.nth hs j) (built hs x) k) eqs (retn 0)))) producers in
  let target = Random.State.int st n in
  let answer r = same r (lit nat) (retn 1) (same r (lit bool) (retn 2) (same r (t next [ lit nat ]) (retn 3) (retn 4))) in
  let body = attempt (giving n (List.map fst rules) (fun hs -> settled_at (List.nth hs target) answer)) ret (fun _ -> retn 99) in
  let name = Printf.sprintf "%s; settled %s" (String.concat " | " (List.map (fun (later, eqs) ->
      (if later then "later: " else "") ^ String.concat ", " (List.map (fun (i, x) -> show_spec (Hole_ i) ^ " = " ^ shown x) eqs)) producers))
      (show_spec (Hole_ target)) in
  (name, (10, holes 1 (fun _ -> body)) :: rules)

(* Random programs of a read of every value of a hole's class (Machine.v
   `Each`): producers tell holes values among 4, next(3) (which is 4), Nat
   and List and Pair of them, so a class holds values that are not one
   term; a copier reads every value of one of their holes and tells a
   fourth, which no producer names, the value or Wrapped of it, a head
   no producer tells, beside the producers or in an attempt; the block
   reads a hole settled. A copier that tells a larger value that a class
   it reads holds a part of (List of a value, where a producer tells
   List) grows that class without end in some orders, before the
   conflict that ends it is met, as any rule that tells larger values
   does. *)
let wrapped = 12
let random_copies st =
  let n = 3 in
  let rec spec depth = match Random.State.int st (if depth = 0 then 4 else 6) with
    | 0 -> Hole_ (Random.State.int st n) | 1 -> Atom 4 | 2 -> Atom 99 | 3 -> Atom nat
    | 4 -> List_ (spec (depth - 1)) | _ -> Pair_ (spec (depth - 1), spec (depth - 1)) in
  let rec built hs = function
    | Atom 99 -> t next [ lit 3 ] | Hole_ i -> List.nth hs i | Atom k -> lit k
    | List_ x -> lst (built hs x) | Pair_ (a, b) -> t pair [ built hs a; built hs b ] in
  let rec shown = function Atom 99 -> "next(3)" | Atom 4 -> "4" | Hole_ i -> show_spec (Hole_ i) | Atom k -> show_spec (Atom k)
    | List_ x -> "List(" ^ shown x ^ ")" | Pair_ (a, b) -> "Pair(" ^ shown a ^ "," ^ shown b ^ ")" in
  let producers = List.init 2 (fun _ -> List.init (1 + Random.State.int st 2) (fun _ -> (Random.State.int st n, spec 1))) in
  let rules = List.mapi (fun i eqs ->
      (20 + i, given n (fun hs -> List.fold_right (fun (j, x) k -> tell (List.nth hs j) (built hs x) k) eqs (retn 0)))) producers in
  let from = Random.State.int st n and into = n and wrap = Random.State.bool st
  and inside = Random.State.int st 3 = 0 and target = Random.State.int st (n + 1) in
  let copier = (60, given (n + 1) (fun hs -> each_value (List.nth hs from)
                                         (fun v -> tell (List.nth hs into) (if wrap then t wrapped [ v ] else v) (retn 0)) (retn 0))) in
  let answer r = same r (lit 4) (retn 1) (same r (t next [ lit 3 ]) (retn 2) (same r (lit nat) (retn 3) (retn 4))) in
  let body hs = if inside then attempt (check_at 60 0 (retn 0)) (fun _ -> settled_at (List.nth hs target) answer) (fun _ -> retn 99)
                else settled_at (List.nth hs target) answer in
  let name = Printf.sprintf "%s; every value of %s told %s%s%s; settled %s"
      (String.concat " | " (List.map (fun eqs -> String.concat ", " (List.map (fun (i, x) -> show_spec (Hole_ i) ^ " = " ^ shown x) eqs)) producers))
      (show_spec (Hole_ from)) (show_spec (Hole_ into)) (if wrap then " as Wrapped" else "") (if inside then " in an attempt" else "")
      (show_spec (Hole_ target)) in
  (name, (10, giving (n + 1) (List.map fst rules @ (if inside then [] else [ 60 ])) body) :: copier :: rules)

(* A program of the holes' store as a system, and a check of it: every
   order ends alike, decided, and as expected where something is. *)
let holes_system rules : system = List.map (fun (k, b) -> (k, b 0)) rules
let rec check_holes (name, rules, expected) = check_holes_opt (name, rules, Some expected)
and check_holes_opt (name, rules, expected) =
  let rec chosen = function Some (Joined (off, on)) -> chosen (Some (if !Codes.imitating then on else off)) | e -> e in
  let told, expected = match chosen expected with Some (Told e) -> true, Some e | e -> false, e in
  let sys = holes_system rules in
  by_codes := false;
  (* a program expected to end two ways has pairs that do not meet, and
     machines alike that end apart: they are what it shows, no failure *)
  let confluence_before = !confluence and alike_before = !alike_steps and stays_before = !stays in
  let ends, was_cut, n = explore_with (lang sys) (lazy name) sys [0] [0] [] in
  if expected = Some Differs || told then (confluence := confluence_before; alike_steps := alike_before; stays := stays_before);
  dump_system sys was_cut;
  states := !states + n; if was_cut then incr cut;
  let all = lazy (name ^ "\n      " ^ String.concat "\n      " (List.map show_ending ends)) in
  if Sys.getenv_opt "SHOW" <> None then Printf.printf "%s (%d states)\n      %s\n%!" name n (String.concat "\n      " (List.map show_ending ends));
  let alike = match ends with e :: rest -> List.for_all (fun e' -> e'.verdicts = e.verdicts) rest | [] -> false in
  note c3 (if expected = Some Differs then not alike else alike) all;
  if expected <> Some Differs && not told then
    note cc (match ends with e :: rest -> List.for_all (fun e' -> e'.read_classes = e.read_classes) rest | [] -> true)
      (lazy (name ^ "\n      " ^ String.concat "\n      " (List.map (fun e -> String.concat "; " e.read_classes) ends)));
  if expected <> Some Faults then
    note c5 (List.for_all (fun e -> List.for_all (fun (_, v) -> v <> Open) e.verdicts) ends) all;
  note ch (ends <> [] && List.for_all (fun e -> match expected, List.assoc 0 e.verdicts with
      | Some Faults, _ -> e.fault
      | _ when e.fault -> false
      | None, _ -> true
      | Some (Answers h), Answer v -> v = h
      | Some (Classes (h, n)), Answer v ->
          let values c = match String.index_opt c '{' with
            | Some i -> let inner = String.sub c i (String.length c - i) in
                List.length (String.split_on_char ',' inner)
            | None -> 0 in
          v = h && List.fold_left (fun m c -> max m (values c)) 0 e.classes = n
      | Some Refuses, Refusal -> true
      | Some Differs, _ -> true
      | _ -> false) ends) all
let random_holes_part seed count =
  let st = Random.State.make [| seed |] in
  let saved = !cap and cuts = !cut in
  cap := 5_000;
  for i = 1 to count do check_holes_opt (random_holes st (i mod 2 = 0)) done;
  Printf.printf "  %d cut short at %d states\n" (!cut - cuts) !cap;
  cut := cuts; cap := saved;
  count

(* Random programs that nest attempts, trials and rounds, each a level
   of the holes' store. A level makes holes, gives every hole made so far
   to producers beside each other (checks telling equations of them), may
   make a check of a later stage whose trial runs a level of its own, and
   then reads the head of a hole, or goes on in an attempt or a round
   around a level inside. A round's first run is the level inside; its
   next run, from what the first answered, may tell equations of its own.
   No verdict is expected but one in every order, with the invariants,
   local confluence and alike machines stepping alike. A failure is
   shrunk to its smallest program. *)
type wrap = In_attempt | In_round of (int * spec) list option
type level = { fresh : int; producers : (int * spec) list list; trial : level option;
               inner : (wrap * level) option; read : int;
               (* the holes whose element the level makes, by the
                  description 0 of the hole, and tells the hole the List
                  of: a tell every maker of the element makes alike; and
                  whether the level reads the element of the hole it
                  reads *)
               elements : int list; read_element : bool }
let rec show_level l =
  let eqs e = String.concat ", " (List.map (fun (i, x) -> show_spec (Hole_ i) ^ " = " ^ show_spec x) e) in
  Printf.sprintf "{%d new%s%s%s; %s%s}" l.fresh
    (String.concat "" (List.map (fun i -> Printf.sprintf " | element of %s" (show_spec (Hole_ i))) l.elements))
    (String.concat "" (List.map (fun e -> " | " ^ eqs e) l.producers))
    (match l.trial with Some t -> " | trial " ^ show_level t | None -> "")
    (match l.inner with
     | None -> "read " ^ show_spec (Hole_ l.read)
     | Some (In_attempt, i) -> "attempt " ^ show_level i
     | Some (In_round again, i) -> "round " ^ show_level i ^ (match again with Some e -> " then " ^ eqs e | None -> ""))
    (if l.read_element && l.inner = None then "'s element" else "")
(* Whether a level makes the elements of holes by their description
   (the family "holes described, nested"); the other families draw none. *)
let elements_drawn = ref false
let rec random_level st seen depth =
  let fresh = if seen = 0 then 1 + Random.State.int st 2 else Random.State.int st 2 in
  let n = seen + fresh in
  let eqs () = List.init (1 + Random.State.int st 2) (fun _ -> (Random.State.int st n, random_spec st n 1)) in
  let producers = List.init (Random.State.int st 3) (fun _ -> eqs ()) in
  let trial = if depth > 0 && Random.State.int st 4 = 0 then Some (random_level st n (depth - 1)) else None in
  let inner = if depth > 0 then match Random.State.int st 3 with
      | 0 -> Some (In_attempt, random_level st n (depth - 1))
      | 1 -> Some (In_round (if Random.State.bool st then Some (eqs ()) else None), random_level st n (depth - 1))
      | _ -> None else None in
  let read = Random.State.int st n in
  let elements = if !elements_drawn then List.init (Random.State.int st 3) (fun _ -> Random.State.int st n) else [] in
  let read_element = !elements_drawn && Random.State.bool st in
  { fresh; producers; trial; inner; read; elements; read_element }
(* The rules of a level, numbered: producers from 60, trials' questions
   (stage 1) from 50, rounds (asking themselves) from 40 (`declare`). *)
type numbered = { lvl : level; prods : int list; trial_q : (int * numbered) option; inner_q : (wrap * int * numbered) option }
let rec number (p, t, r) l =
  let prods = List.mapi (fun i _ -> p + i) l.producers in
  let next = (p + List.length prods, t, r) in
  let trial_q, (p, t, r) = match l.trial with
    | Some tl -> let (p', t', r') = next in let tn, nx = number (p', t' + 1, r') tl in Some (t', tn), nx
    | None -> None, next in
  let inner_q, nx = match l.inner with
    | Some (w, i) -> let ni, nx = number (p, t, r + 1) i in Some (w, r, ni), nx
    | None -> None, (p, t, r) in
  { lvl = l; prods; trial_q; inner_q }, nx
(* [len]: the length of the scope the level runs in *)
let rec nest_prog hs len n =
  holes n.lvl.fresh (fun ls -> let hs' = hs @ ls in
    let checks = n.prods @ (match n.trial_q with Some (q, _) -> [ q ] | None -> []) in
    let element i k = made 0 [ List.nth hs' i ] k in
    let body = match n.inner_q with
      | None when n.lvl.read_element -> element n.lvl.read (fun e -> head e ret)
      | None -> head (List.nth hs' n.lvl.read) ret
      | Some (In_attempt, _, i) -> attempt (nest_prog hs' (len + 1) i) ret (fun _ -> retn 99)
      | Some (In_round _, q, _) -> ruled_at q len ret (fun _ -> retn 98) in
    let body = List.fold_right (fun i k -> element i (fun e -> tell (List.nth hs' i) (lst e) k)) n.lvl.elements body in
    define_or (t holds hs') (List.fold_right (fun q k -> check_at q len k) checks body) ret refuse_of)
(* [seen]: how many holes the levels around made *)
let rec nest_rules seen n =
  let given k = given (seen + n.lvl.fresh) k in
  let inner = nest_rules (seen + n.lvl.fresh) in
  List.map2 (fun q e -> (q, given (fun hs -> tells hs e (retn 0)))) n.prods n.lvl.producers
  @ (match n.trial_q with
     | Some (q, tn) -> (q, given (fun hs -> attempt (nest_prog hs 1 tn) (fun _ -> retn 0) (fun _ -> retn 0))) :: inner tn
     | None -> [])
  @ (match n.inner_q with
     | Some (In_round again, q, i) ->
         (q, round q (given (fun hs -> nest_prog hs 1 i))
               (fun x -> match again with Some e -> given (fun hs -> tells hs e (ret x)) | None -> ret x)) :: inner i
     | Some (In_attempt, _, i) -> inner i
     | None -> [])
let nest_program top =
  let n, _ = number (60, 50, 40) top in
  (show_level top, (10, nest_prog [] 0 n) :: nest_rules 0 n, None)

(* Smaller levels: a part dropped or made plainer. *)
let rec smaller l =
  let drop i xs = List.filteri (fun j _ -> j <> i) xs in
  let ok l' = let rec seen_ok n l = let n = n + l.fresh in
                l.read < n && List.for_all (fun i -> i < n) l.elements && List.for_all (List.for_all (fun (i, x) -> let rec ok_s = function
                  | Hole_ j -> j < n | Atom _ -> true | List_ a -> ok_s a | Pair_ (a, b) -> ok_s a && ok_s b in i < n && ok_s x)) l.producers
                && (match l.trial with Some t -> seen_ok n t | None -> true)
                && (match l.inner with Some (_, i) -> seen_ok n i | None -> true) in seen_ok 0 l' in
  List.filter ok (
    List.mapi (fun i _ -> { l with producers = drop i l.producers }) l.producers
    @ List.concat (List.mapi (fun i e -> List.mapi (fun j _ -> { l with producers = List.mapi (fun k e' -> if k = i then drop j e else e') l.producers })
                                             (if List.length e > 1 then e else [])) l.producers)
    @ (match l.trial with Some t -> { l with trial = None } :: List.map (fun t' -> { l with trial = Some t' }) (smaller t) | None -> [])
    @ (match l.inner with
       | Some (w, i) -> { l with inner = None }
                        :: (match w with In_round (Some _) -> [ { l with inner = Some (In_round None, i) } ] | _ -> [])
                        @ List.map (fun i' -> { l with inner = Some (w, i') }) (smaller i)
       | None -> [])
    @ List.mapi (fun i _ -> { l with elements = drop i l.elements }) l.elements
    @ (if l.read_element then [ { l with read_element = false } ] else [])
    @ (if l.fresh > 0 then [ { l with fresh = l.fresh - 1 } ] else []))
let nest_failures () = let (_, f, _) = !confluence and (_, a, _) = !alike_steps and (_, b, _) = !broken in c3.fails + c5.fails + f + a + b
let check_nest l = let (name, rules, _) = nest_program l in
  let sys = holes_system rules in
  let before = nest_failures () in
  by_codes := false;
  let ends, was_cut, n = explore_with (lang sys) (lazy name) sys [0] [0] [] in
  dump_system sys was_cut;
  states := !states + n; if was_cut then incr cut;
  let all = lazy (name ^ "\n      " ^ String.concat "\n      " (List.map show_ending ends)) in
  note c3 (match ends with e :: rest -> List.for_all (fun e' -> e'.verdicts = e.verdicts) rest | [] -> false) all;
  note cc (match ends with e :: rest -> List.for_all (fun e' -> e'.read_classes = e.read_classes) rest | [] -> true)
    (lazy (name ^ "\n      " ^ String.concat "\n      " (List.map (fun e -> String.concat "; " e.read_classes) ends)));
  note c5 (List.for_all (fun e -> List.for_all (fun (_, v) -> v <> Open) e.verdicts) ends) all;
  nest_failures () > before
let random_nest_part seed count =
  let st = Random.State.make [| seed |] in
  let saved = !cap and cuts = !cut and states0 = !states in
  cap := 5_000;
  let failed = ref None and failures = ref 0 in
  for _ = 1 to count do
    let l = random_level st 0 2 in
    if check_nest l then begin incr failures; if !failed = None then failed := Some l end
  done;
  Printf.printf "  %d programs, %d states, %d failed, %d cut short at %d states\n" count (!states - states0) !failures (!cut - cuts) !cap;
  (match !failed with
   | Some l ->
       (* shrink: take the first smaller program that still fails *)
       let rec shrink l = match List.find_opt check_nest (smaller l) with Some l' -> shrink l' | None -> l in
       let l' = shrink l in
       let (name, _, _) = nest_program l' in
       Printf.printf "  FAILED; smallest: %s\n" name;
       if Sys.getenv_opt "SHOW" <> None then ignore (let (_, rules, _) = nest_program l' in
         let sys = holes_system rules in
         let ends, _, _ = explore_with (lang sys) (lazy name) sys [0] [0] [] in
         List.iter (fun e -> Printf.printf "      %s\n" (show_ending e)) ends)
   | None -> ());
  cut := cuts; cap := saved;
  count

let check_freezing (name, l, expected) =
  let ends, was_cut, n = explore_with l (lazy name) [] [0] [0] [] in
  states := !states + n; if was_cut then incr cut;
  let all = lazy (name ^ "\n      " ^ String.concat "\n      " (List.map show_ending ends)) in
  if Sys.getenv_opt "SHOW" <> None then Printf.printf "%s\n%!" (Lazy.force all);
  let faults, clean = List.partition (fun e -> e.fault) ends in
  let alike = match clean with e :: rest -> List.for_all (fun e' -> e'.verdicts = e.verdicts && e'.owned = e.owned) rest | [] -> true in
  note c3 alike all;
  note c5 (List.for_all (fun e -> List.for_all (fun (_, v) -> v <> Open) e.verdicts) clean) all;
  note cf (match expected with
      | Ends -> faults = [] && clean <> []
      | Faults -> clean = [] && faults <> []
      | Quasi -> clean <> [] && faults <> []) all

(* One program in its own language, in every order: one ending, no block
   undecided, and Design.v's answer, or its answer by the text where
   [by_text]. *)
let check_custom name (l : lang) order by_text =
  let ends, was_cut, n = explore_with l (lazy name) [] [0] order [] in
  states := !states + n; if was_cut then incr cut;
  let all = lazy (name ^ "\n      " ^ String.concat "\n      " (List.map show_ending ends)) in
  if Sys.getenv_opt "SHOW" <> None then Printf.printf "%s\n%!" (Lazy.force all);
  note c3 (match ends with e :: rest -> List.for_all (fun e' -> e'.verdicts = e.verdicts) rest | [] -> true) all;
  note c5 (List.for_all (fun e -> List.for_all (fun (_, v) -> v <> Open) e.verdicts) ends) all;
  let a = match Engine.go l.improve l.final cells_of l.rule l.declare false 300 (TRun (Ask (Ruled (block_kind 0, []), fun r -> Ret r))) at_start with
    | Some (Gives (Ok v), _) -> if v >= 1 then Answer (v - 1) else Refusal
    | Some (Gives (Refused _), _) | Some (Stops (Conflict _), _) -> Refusal
    | _ -> Open in
  match ends with
  | e :: _ -> let m = List.assoc 0 e.verdicts in
      if a <> Open && m <> Open then begin
        incr both;
        if a <> m then (if by_text then incr text_order else begin
            incr differ; if !first_diff = None then first_diff := Some (Printf.sprintf "%s\n      A: %s" (Lazy.force all) (show_said a)) end)
      end
  | [] -> ()

let run_named () =
  List.iter (fun (name, sys) ->
      Printf.printf "\n%s\n  %s\n" name (show_sys sys);
      (match run_a sys [0; 1] [0; 1] [] with
       | Some e -> Printf.printf "  A:  %s\n" (show_ending e)
       | None -> Printf.printf "  A:  ran out\n");
      let ends, was_cut, n = explore sys [0; 1] [0; 1] [] in
      List.iter (fun e -> Printf.printf "  M:  %s\n" (show_ending e)) ends;
      Printf.printf "      (%d states%s)\n" n (if was_cut then ", cut short" else ""))
    named;
  List.iter (fun (name, l, order) ->
      Printf.printf "\n%s\n" name;
      let ends, was_cut, n = explore_with l (lazy name) [] [0] order [] in
      List.iter (fun e -> Printf.printf "  M:  %s\n" (show_ending e)) ends;
      Printf.printf "      (%d states%s)\n" n (if was_cut then ", cut short" else "")) reach;
  let runs, fails, first = !broken in
  Hashtbl.iter (fun k v -> Printf.printf "  broken: %s, first in %s\n" k v) broken_why;
  Printf.printf "\nthe invariants the order theorems take: %d states, %d failures%s\n" runs fails
    (match first with Some m -> "; first in: " ^ m | None -> "")

(* ------------------------------------------------------------ sweeps *)

let rec mentions k = function
  | PAsk (QRuled j, a, b) -> j = k || mentions k a || mentions k b
  | PAsk (_, a, b) | PAttempt (a, _, b) | PPut (_, a, b) | PDefine (_, a, b) | PSame (_, _, a, b) -> mentions k a || mentions k b
  | PDefineOr (_, a, b, c) -> mentions k a || mentions k b || mentions k c
  | PTell (_, _, c) -> mentions k c
  | PCheck (j, _, c) | PCheckIn (j, _, c) | PCheckAt (j, _, _, c) -> j = k || mentions k c
  | PRet _ | PRefuse _ | PGive _ | PRefuseOf _ -> false
let rec mentions_attempt k = function
  | PAttempt (b, c, d) -> mentions k b || mentions_attempt k c || mentions_attempt k d
  | PAsk (_, a, b) | PPut (_, a, b) | PDefine (_, a, b) | PSame (_, _, a, b) -> mentions_attempt k a || mentions_attempt k b
  | PDefineOr (_, a, b, c) -> mentions_attempt k a || mentions_attempt k b || mentions_attempt k c
  | PTell (_, _, c) | PCheck (_, _, c) | PCheckIn (_, _, c) | PCheckAt (_, _, _, c) -> mentions_attempt k c
  | PRet _ | PRefuse _ | PGive _ | PRefuseOf _ -> false

(* Each sweep: the programs of each role. Roles not named are [Ok 0]. *)
let wide = { blocks = 2; owned = 2; values = 3; kinds = [0; 1; 2; 3]; cells = true; wide = true }
let sweeps = [
  (* every verb in block 0's work, block 1 one node *)
  "verbs", (fun () -> [ (block_kind 0, up_to wide 3); (block_kind 1, up_to wide 1) ]);
  (* two blocks, each up to two nodes *)
  "blocks", (fun () -> [ (block_kind 0, up_to wide 2); (block_kind 1, up_to wide 2) ]);
  (* the same, block 1 one node: small enough to check every pair of steps *)
  (* #1039's witness (Reach6.v), as a family: block 0 makes a hole and
     puts it in slot 0; a check of q0 beside tells the hole; q2 asks
     itself on the hole and checks q5 against what it assumed; q5 reads
     the hole, and its answers join only where equal. *)
  "witness", (fun () ->
      let answers = [ Var 0; Lit 0; Lit 1 ] and lits = [ 0; 1; 2 ] in
      let q2s = List.concat_map (fun a -> List.concat_map (fun l -> List.map (fun no ->
                    PAsk (QRuledIn 2, PCheckIn (5, a, PRet (Some l)), no)) [ PRet None; PRet (Some 0) ]) lits) answers
                @ List.concat_map (fun a -> List.map (fun l ->
                    PCheckIn (5, a, PAsk (QRuledIn 2, PRet (Some l), PRet None))) lits) [ Lit 0; Lit 1; Lit 2 ] in
      let q5s = List.concat_map (fun v -> List.map (fun r ->
                    PAsk (QValue, PAsk (QAtLeast (Coded 0, Lit v), PRet (Some r), PRet None), PRet None)) lits) [ 1; 2 ]
                @ List.map (fun r -> PAsk (QValue, PAsk (QFinal (Coded 0), PRet (Some r), PRet None), PRet None)) lits in
      let q0s = PRet (Some 0) :: List.map (fun v -> PAsk (QValue, PTell (Coded 0, Lit v, PRet (Some 0)), PRet None)) lits in
      [ (block_kind 0, [ PAsk (QHole, PDefine (Var 0, PCheckIn (0, Lit 0, PAsk (QRuledIn 2, PRet (Some 0), PRet None)),
                                               PRet (Some 0)), PRet (Some 9)) ]);
        (0, q0s); (2, q2s); (5, q5s) ]);
  (* #1039's Reach7.v as a family: block 0 runs bare, outside every
     attempt (bare := Refused), or in a try; it makes a hole, puts it in
     slot 0, checks q0 (which tells the hole), and asks q2, which asks
     itself and tells the hole too, or what it assumes of itself; a
     refusal of the ask is taken by the rule, which goes on. The block is
     also written with the check after the ask. *)
  "bare", (fun () ->
      let lits = [ 0; 1; 2 ] in
      let tell_hole v k = PAsk (QValue, PTell (Coded 0, Lit v, k), PRet None) in
      let q2s = List.concat_map (fun v -> List.map (fun r -> tell_hole v (PRet (Some r))) [ 0; 1 ]) lits
                @ List.concat_map (fun v -> List.map (fun r -> PAsk (QRuledIn 2, tell_hole v (PRet (Some r)), PRet None)) [ 0; 1 ]) lits
                (* a round that tells the hole what it assumes of itself *)
                @ List.map (fun r -> PAsk (QRuledIn 2, PAsk (QValue, PTell (Coded 0, Var 1, PRet (Some r)), PRet None), PRet None)) lits in
      let q0s = PRet (Some 0) :: List.map (fun v -> tell_hole v (PRet (Some 0))) lits in
      let block after = PAsk (QHole, PDefine (Var 0, PCheckIn (0, Lit 0, PAsk (QRuledIn 2, PRet (Some 1), after)), PRet (Some 1)),
                              PRet (Some 9)) in
      let blocks = [ block (PRet (Some 2)); block (PRet None) ] in
      [ (block_kind 0, blocks @ List.filter_map check_after_ask blocks); (bare, [ PRet None; PRet (Some 0) ]);
        (0, q0s); (2, q2s) ]);
  "pairs", (fun () -> [ (block_kind 0, up_to wide 2); (block_kind 1, up_to wide 1) ]);
  (* a later stage: block 0 checks or asks q1, q1 up to three nodes *)
  "trials", (fun () -> [ (block_kind 0, List.filter (mentions 1) (up_to wide 2));
                         (1, up_to { wide with kinds = [0] } 3) ]);
  (* a trial inside a trial: q1's attempt holds an attempt, beside a check
     of block 0 waiting on its fact *)
  "nested", (fun () ->
      let small = up_to { wide with kinds = [] } in
      [ (block_kind 0, [ PCheck (1, Lit 0, PRet (Some 0));
                         PCheck (0, Lit 0, PCheck (1, Lit 0, PRet (Some 0))) ]);
        (0, [ PAsk (QFinal (Own (0, 0)), PTell (Own (0, 1), Var 0, PRet (Some 0)), PRet None) ]);
        (1, List.concat_map (fun b -> List.concat_map (fun k1 -> List.map (fun k2 ->
                PAttempt (PAttempt (b, k1, k2), PRet (Some 0), PRet (Some 1))) (small 1)) (small 1)) (small 2)) ]);
  (* a question that asks itself, and every contribution joined *)
  "rounds", (fun () ->
      let into_fact q = PAsk (QRuled q, PTell (Own (0, 0), Var 0, PRet (Some 0)), PRet (Some 1)) in
      [ (block_kind 0, [ into_fact 2; into_fact 3; PCheck (2, Lit 1, PRet (Some 0)) ]);
        (2, up_to { wide with kinds = [2] } 3); (0, [ PRet (Some 1); PRet None ]) ]);
]

let rec product = function
  | [] -> [ [] ]
  | (k, ws) :: rest -> let tails = product rest in List.concat_map (fun w -> List.map (fun t -> (k, w) :: t) tails) ws

(* ------------------------------------------------------------ the quick check *)

(* The failures counted so far, of each check that must not fail. *)
let failures () =
  let f (_, x, _) = x in
  [ ("3 every order", c3.fails); ("4 more facts", c4.fails); ("5 undecided", c5.fails); ("7 stuck log", c7w.fails);
    ("freezing as expected", cf.fails); ("holes as expected", ch.fails); ("a hole's class alike", cc.fails); ("invariants", f !broken); ("local confluence", f !confluence); ("alike steps", f !alike_steps); ("settled stays", f !stays);
    ("A and M differ", !differ); ("cut short", !cut) ]
let firsts () =
  let f (_, _, x) = x in
  List.filter_map Fun.id [ c3.first; cf.first; ch.first; cc.first; c4.first; c5.first; c7w.first; f !broken; f !confluence; f !alike_steps; f !stays; !first_diff ]

(* The quick check's budget: each part's share of states, and of pairs
   checked for local confluence. Its cost is counted, never timed, so its
   bound is the same on a machine at rest and on one under load. A part
   over its share is the finding, and is made smaller, not given more. *)
let shares = [
  ("named programs", 8_000, 22_000);
  ("witnesses in their own language", 300, 200);
  ("facts read whole", 2_000, 5_000);
  ("holes as a store of equations", 171_000, 1_131_000);
  ("holes, random", 40_000, 400_000);
  ("holes nested, random", 60_000, 1_200_000);
  ("holes described, nested, random", 23_000, 700_000);
  ("holes read by every value, random", 36_000, 400_000);
  ("holes settled beside defaults, random", 6_000, 17_000);
  ("family verbs", 38_000, 0);
  ("family blocks", 200_000, 0);
  ("family trials", 91_000, 0);
  ("family nested", 232_000, 0);
  ("family rounds", 13_000, 0);
  ("family witness", 102_000, 330_000);
  ("family bare", 102_000, 205_000);
  ("random, seed 1", 134_000, 540_000) ]

(* A part of the quick check, with what it counted against its share;
   with PART, only the parts whose name starts with it run. *)
let part name (run : unit -> int) =
  match Sys.getenv_opt "PART" with
  | Some p when not (String.length name >= String.length p && String.sub name 0 (String.length p) = p) -> ()
  | _ ->
  let before = failures () and s0 = !states and (p0, _, _) = !confluence and m0 = !stepped and f0 = !fingerprinted in
  let systems = run () in
  let after = failures () in
  let failed = List.filter_map (fun ((k, a), (_, b)) -> if b > a then Some (Printf.sprintf "%s %d" k (b - a)) else None)
      (List.combine before after) in
  let (p1, _, _) = !confluence in
  let states = !states - s0 and pairs = p1 - p0 in
  let over = match List.find_opt (fun (n, _, _) -> n = name) shares with
    | Some (_, s, p) -> (if states > s then [ Printf.sprintf "states over their share %d" s ] else [])
                        @ (if pairs > p then [ Printf.sprintf "pairs over their share %d" p ] else [])
    | None -> [] in
  Printf.printf "%-38s %5d systems %8d states %8d pairs %8d stepped %8d fingerprints  %s\n%!" name systems states pairs
    (!stepped - m0) (!fingerprinted - f0)
    (if failed = [] && over = [] then "ok" else "FAILED: " ^ String.concat ", " (failed @ over))

(* A random program of the whole grammar, of about [size] nodes, with
   [depth] results in scope. *)
let rec random_prog st depth size =
  let pick l = List.nth l (Random.State.int st (List.length l)) in
  let value () = if depth > 0 && Random.State.bool st then Var (Random.State.int st depth) else Lit (Random.State.int st 3) in
  let fact () = match Random.State.int st 4 with
    | 0 | 1 -> Own (Random.State.int st 2, Random.State.int st 2)
    | 2 when depth > 0 -> Cell (Random.State.int st depth)
    | _ when depth > 0 -> Coded (Random.State.int st depth)
    | _ -> Own (0, 0) in
  let kind () = pick [ 0; 1; 2; 3; 4; 5 ] in
  let question () = match Random.State.int st 9 with
    | 0 -> QFinal (fact ()) | 1 -> QAtLeast (fact (), Lit (Random.State.int st 3)) | 2 -> QHole | 3 -> QName
    | 4 -> QRuled (kind ()) | 5 -> QRuledIn (kind ()) | 6 -> QValue | 7 -> QDepth | _ -> QForce in
  let leaf () = match Random.State.int st 5 with 0 -> PRet None | 1 -> PRefuse 1 | _ -> PRet (Some (Random.State.int st 3)) in
  if size <= 1 then leaf () else
  let rest = size - 1 in
  let split () = let i = 1 + Random.State.int st (max 1 (rest - 1)) in (i, max 1 (rest - i)) in
  match Random.State.int st 9 with
  | 0 | 1 -> let i, j = split () in PAsk (question (), random_prog st (depth + 1) i, random_prog st (depth + 1) j)
  | 2 -> PTell (fact (), value (), random_prog st depth rest)
  | 3 -> PCheck (kind (), value (), random_prog st depth rest)
  | 4 -> PCheckIn (kind (), value (), random_prog st depth rest)
  | 5 -> let i, j = split () in PAttempt (random_prog st depth i, random_prog st (depth + 1) j, random_prog st (depth + 1) (max 1 (j / 2)))
  | 6 -> let i, j = split () in PPut (pick [ PBind; PContext ], random_prog st depth i, random_prog st (depth + 1) j)
  | 7 -> let i, j = split () in PDefine (value (), random_prog st depth i, random_prog st (depth + 1) j)
  | _ -> leaf ()

let random_system st : system =
  let r size = random_prog st 0 (1 + Random.State.int st size) in
  [ (block_kind 0, r 7); (block_kind 1, r 3); (bare, (if Random.State.bool st then PRet None else PRet (Some 0)));
    (0, r 4); (1, r 4); (2, r 4); (4, r 3); (5, r 3) ]

(* Smaller programs to try in place of [w]: a leaf, or a part of it. *)
let smaller w =
  let parts = match w with
    | PAsk (_, a, b) | PAttempt (a, b, _) | PPut (_, a, b) | PDefine (_, a, b) | PSame (_, _, a, b) -> [ a; b ]
    | PDefineOr (_, a, b, c) -> [ a; b; c ]
    | PTell (_, _, k) | PCheck (_, _, k) | PCheckIn (_, _, k) | PCheckAt (_, _, _, k) -> [ k ]
    | PRet _ | PRefuse _ | PGive _ | PRefuseOf _ -> [] in
  List.filter (fun x -> size x < size w) ([ PRet (Some 0); PRet None ] @ parts)

(* Whether checking [sys] adds a failure; the counts are put back. *)
let fails_on sys =
  let saved = (c3.fails, c4.fails, c5.fails, c7w.fails, !broken, !confluence, !stays, !differ, !cut, !alike_steps) in
  let before = failures () in
  check_system sys;
  let failed = List.exists2 (fun (k, a) (_, b) -> k <> "cut short" && b > a) before (failures ()) in
  let (a, b, c, d, e, f, g, h, i, j) = saved in
  c3.fails <- a; c4.fails <- b; c5.fails <- c; c7w.fails <- d; broken := e; confluence := f; stays := g; differ := h; cut := i;
  alike_steps := j;
  failed

(* A failing system made as small as it goes on failing. *)
let rec shrink sys =
  let tries = List.concat_map (fun (k, w) -> List.map (fun w' -> (k, w') :: List.remove_assoc k sys) (smaller w)) sys in
  match List.find_opt fails_on tries with Some sys' -> shrink sys' | None -> sys

let random_search seed count =
  let st = Random.State.make [| seed |] in
  let saved_cap = !cap and cuts = !cut in
  cap := 5_000;
  let shrunk = ref None in
  for _ = 1 to count do
    let sys = random_system st in
    if !shrunk = None && fails_on sys then shrunk := Some (shrink sys);
    check_system sys
  done;
  (match !shrunk with Some sys -> Printf.printf "  smallest failing: %s\n" (show_sys sys) | None -> ());
  Printf.printf "  %d cut short at %d states\n" (!cut - cuts) !cap;
  cut := cuts; cap := saved_cap;
  count

(* The families, each cut to its share of the minute. *)
let quick_families = [
  "verbs", false, (fun () -> [ (block_kind 0, List.filteri (fun i _ -> i mod 80 = 0) (up_to wide 3)) ]);
  "blocks", false, (fun () -> [ (block_kind 0, up_to wide 2); (block_kind 1, up_to wide 1) ]);
  "trials", false, (fun () -> [ (block_kind 0, List.filter (mentions 1) (up_to wide 2)); (1, up_to { wide with kinds = [0] } 2) ]);
  "nested", false, (fun () -> List.map (fun (k, ws) -> (k, if k = 1 then List.filteri (fun i _ -> i mod 2 = 0) ws else ws))
                                (List.assoc "nested" sweeps ()));
  "rounds", false, (fun () -> [ (block_kind 0, [ PAsk (QRuled 2, PTell (Own (0, 0), Var 0, PRet (Some 0)), PRet (Some 1)) ]);
                                (2, up_to { wide with kinds = [2] } 2); (0, [ PRet (Some 1); PRet None ]) ]);
  "witness", true, (fun () ->
      List.map (fun (k, ws) -> (k, if k = 2 then List.filteri (fun i _ -> i mod 4 = 0) ws
                                   else if k = 5 then List.filteri (fun i _ -> i mod 2 = 0) ws else ws)) (List.assoc "witness" sweeps ()));
  "bare", true, (fun () -> List.assoc "bare" sweeps ());
]

let report_holes () =
  Printf.printf "holes: %d programs, %d states; every order alike: %d failed; undecided: %d; as expected: %d failed%s\n"
    (List.length holes_programs) !states c3.fails c5.fails ch.fails
    (match ch.first, c3.first with Some f, _ | None, Some f -> "\n  first: " ^ f | _ -> "");
  Printf.printf "classes alike in every order: %d failed%s\n" cc.fails (match cc.first with Some f -> "; first in: " ^ f | None -> "");
  let (p, f, first) = !confluence in
  Printf.printf "local confluence: %d pairs, %d failed%s\n" p f (match first with Some x -> "; first in: " ^ x | None -> "");
  let (p, f, first) = !alike_steps in
  Printf.printf "alike machines end alike: %d pairs, %d failed%s\n" p f (match first with Some x -> "; first in: " ^ x | None -> "");
  let (r, f, first) = !broken in
  Printf.printf "invariants: %d states, %d failures%s\n" r f (match first with Some x -> "; first in: " ^ x | None -> "")

let quick () =
  (* the bound that stops a run that does not end: no evidence of cost *)
  ignore (Unix.alarm 1800);
  Sys.set_signal Sys.sigalrm (Sys.Signal_handle (fun _ -> print_endline "FAILED: stopped at the bound of 1800 s"; exit 1));
  let defaults roles = roles @ List.filter (fun (k, _) -> not (List.mem_assoc k roles))
      [ (block_kind 0, [ PRet (Some 0) ]); (block_kind 1, [ PRet (Some 0) ]); (0, [ PRet (Some 0) ]); (1, [ PRet (Some 0) ]);
        (2, [ PRet (Some 0) ]); (4, [ PRet (Some 0) ]) ] in
  checking := true;
  part "named programs" (fun () ->
      List.iter (fun (name, sys) -> by_design := String.length name >= 3 && String.sub name 0 3 = "B2:"; check_system sys) named;
      by_design := false; List.length named);
  part "witnesses in their own language" (fun () ->
      List.iter (fun (name, l, order) -> check_custom name l order false) reach;
      List.iter (fun (name, l, by_text) -> check_custom name l [0] by_text) witnesses;
      List.length reach + List.length witnesses);
  part "facts read whole" (fun () -> List.iter check_freezing freezing; List.length freezing);
  part "holes as a store of equations" (fun () -> List.iter check_holes holes_programs; List.length holes_programs);
  part "holes, random" (fun () -> random_holes_part 7 60);
  part "holes nested, random" (fun () -> random_nest_part 11 60);
  part "holes described, nested, random" (fun () ->
      elements_drawn := true; let n = random_nest_part 13 20 in elements_drawn := false; n);
  part "holes read by every value, random" (fun () ->
      let st = Random.State.make [| 3 |] and saved = !cap and cuts = !cut in
      cap := 5_000;
      for _ = 1 to 24 do let name, rules = random_copies st in check_holes_opt (name, rules, None) done;
      Printf.printf "  %d cut short at %d states\n" (!cut - cuts) !cap;
      cut := cuts; cap := saved; 24);
  part "holes settled beside defaults, random" (fun () ->
      let st = Random.State.make [| 5 |] and saved = !cap in
      cap := 5_000;
      for _ = 1 to 60 do let name, rules = random_totals st in check_holes_opt (name, rules, None) done;
      cap := saved; 60);
  List.iter (fun (name, confluent, roles) ->
      checking := confluent;
      part ("family " ^ name) (fun () -> let systems = product (defaults (roles ())) in List.iter check_system systems; List.length systems))
    quick_families;
  checking := true;
  let seed = try int_of_string (Sys.getenv "SEED") with _ -> 1 and count = try int_of_string (Sys.getenv "DRAWS") with _ -> 200 in
  part (Printf.sprintf "random, seed %d" seed) (fun () -> random_search seed count);
  let budget = List.fold_left (fun (s, p) (_, s', p') -> (s + s', p + p')) (0, 0) shares in
  Printf.printf "%-38s %5s systems %8d states %8d pairs %8d stepped %8d fingerprints; the budget %d states, %d pairs\n"
    "in all" "" !states (let (p, _, _) = !confluence in p) !stepped !fingerprinted (fst budget) (snd budget);
  Hashtbl.iter (fun k v -> Printf.printf "invariant broken: %s, first in %s\n" k v) broken_why;
  match firsts () with [] -> () | l -> Printf.printf "\nfirst failures:\n  %s\n" (String.concat "\n  " l)

let () =
  if Array.length Sys.argv > 2 && Sys.argv.(1) = "dump" then begin
    let out = open_out Sys.argv.(2) in
    dump := Some out; quick (); close_out out;
    Printf.printf "%d systems written to %s\n" !dumps Sys.argv.(2)
  end
  else if Array.length Sys.argv > 1 && Sys.argv.(1) = "quick" then quick ()
  else if Array.length Sys.argv > 1 && Sys.argv.(1) = "named" then run_named ()
  else if Array.length Sys.argv > 1 && Sys.argv.(1) = "join" then begin
    checking := Sys.getenv_opt "NOCONFLUENCE" = None; (match Sys.getenv_opt "CAP" with Some c -> cap := int_of_string c | None -> ()); Codes.imitating := Sys.getenv_opt "NOIMITATE" = None; Codes.through_imitation := Sys.getenv_opt "THROUGH" <> None;
    List.iter check_holes (match Sys.getenv_opt "HOLE" with
        | Some p -> List.filter (fun (n, _, _) -> String.length n >= String.length p && String.sub n 0 (String.length p) = p) (join_programs @ holes_programs @ imitation_programs)
        | None -> join_programs);
    report_holes ();
    Printf.printf "equations taken apart: %d\n" !equations_run end
  else if Array.length Sys.argv > 1 && Sys.argv.(1) = "imitation" then begin
    checking := true; List.iter check_holes imitation_programs; report_holes () end
  else if Array.length Sys.argv > 1 && Sys.argv.(1) = "random" then begin
    checking := true;
    let seed = try int_of_string (Sys.getenv "SEED") with _ -> 1 and count = try int_of_string (Sys.getenv "DRAWS") with _ -> 200 in
    ignore (random_search seed count); report () end
  else if Array.length Sys.argv > 1 && Sys.argv.(1) = "copies" then begin
    (* the random programs of a read of every value alone: SEED, DRAWS *)
    checking := true;
    let st = Random.State.make [| (try int_of_string (Sys.getenv "SEED") with _ -> 3) |] in
    cap := 5_000;
    for _ = 1 to (try int_of_string (Sys.getenv "DRAWS") with _ -> 40) do
      let name, rules = random_copies st in
      if Sys.getenv_opt "SHOW" <> None then Printf.printf "> %s\n%!" name;
      check_holes_opt (name, rules, None) done;
    report_holes () end
  else if Array.length Sys.argv > 1 && Sys.argv.(1) = "holes" then begin
    checking := true;
    let draws = try int_of_string (Sys.getenv "DRAWS") with _ -> 400 in
    let (_, f0, _) = !confluence in let c0 = c3.fails + ch.fails in
    ignore (random_holes_part 7 draws);
    let (_, f1, _) = !confluence in
    Printf.printf "  random: %d programs, %d pairs apart, %d failures of verdict\n" draws (f1 - f0) (c3.fails + ch.fails - c0);
    ignore (random_nest_part 11 (try int_of_string (Sys.getenv "NESTS") with _ -> 400));
    List.iter (fun ((name, _, _) as h) -> let (_, f0, _) = !confluence in check_holes h;
                let (_, f1, _) = !confluence in if f1 > f0 then Printf.printf "  %d pairs apart in: %s\n" (f1 - f0) name)
      (match Sys.getenv_opt "HOLE" with
       | Some p -> List.filter (fun (n, _, _) -> String.length n >= String.length p && String.sub n 0 (String.length p) = p) holes_programs
       | None -> holes_programs);
    Array.iteri (fun k n -> if n > 0 then Printf.printf "  %d pairs meet within %d steps each\n" n k) farther;
    Hashtbl.iter (fun k v -> Printf.printf "  broken: %s, first in %s\n" k v) broken_why;
    Hashtbl.iter (fun (k1, k2, rel) (counts, _) -> if counts.(3) > 0 then
                    Printf.printf "  apart: %s / %s (%s): %d\n" k1 k2 rel counts.(3)) classes;
    report_holes () end
  else begin
    let name = if Array.length Sys.argv > 1 then Sys.argv.(1) else "verbs" in
    let roles = (List.assoc name sweeps) () in
    let defaults = List.filter (fun (k, _) -> not (List.mem_assoc k roles))
        [ (block_kind 0, [ PRet (Some 0) ]); (block_kind 1, [ PRet (Some 0) ]); (0, [ PRet (Some 0) ]); (1, [ PRet (Some 0) ]);
          (2, [ PRet (Some 0) ]); (4, [ PRet (Some 0) ]) ] in
    let roles = roles @ defaults in
    Printf.printf "%s: %s\n%!" name (String.concat ", " (List.map (fun (k, ws) ->
        Printf.sprintf "%s %d" (if is_block k then Printf.sprintf "block%d" (k - 10) else Printf.sprintf "q%d" k) (List.length ws)) roles));
    if Array.length Sys.argv > 2 && Sys.argv.(2) = "count" then
      Printf.printf "%d systems\n" (List.fold_left (fun n (_, ws) -> n * List.length ws) 1 roles)
    else begin
      List.iter check_system (product roles);
      report ()
    end
  end
