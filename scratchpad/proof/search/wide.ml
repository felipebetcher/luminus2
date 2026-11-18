(* The design (A, Design.v's evaluator) against the machine (M,
   ../Machine.v's), over the wider alphabet of lang.ml: scope and puts,
   a question that asks itself, every contribution joined, a second kind
   of join, refusals that carry data, trials inside trials. The machine is
   run in every order of its steps: each state reached is kept by a
   fingerprint, so an order that meets a state already seen stops there.

   ./wide SWEEP [count]                      every system of a sweep (below)
   ./wide named                              the programs written by hand
       below, on A and on M in every order *)
open Engine
open Lang
open Designs

(* ------------------------------------------------------------ the language *)

(* A block's fact 0 joins by the greatest, final at 2; its fact 1 by the
   union of bits, final at 3; a cell is told once. *)
let improve f a b = match fact_of_code f with
  | Owned (_, 1) -> Some (a lor b)
  | Owned _ -> Some (max a b)
  | Made _ -> if a = b then Some a else None
let final f v = match fact_of_code f with Owned (_, 1) -> v = 3 | Owned _ -> v >= 2 | Made _ -> true
let cells_of v = if v >= Codes.offset then [v] else []
let decl ?assumed ?(law = One) stage = { law_of = law; join_of = (fun a b -> Some (max a b)); passes = (fun _ -> true); assumed; stage }
(* 0 propagates; 1 and 4 are of stage 1; 2 asks itself, assuming 0; 3 is
   every contribution of 0 and 2, joined; 5 propagates, and its answers
   join only where equal. *)
let declare k = match k with
  | 1 | 4 -> decl 1 | 2 -> decl ~assumed:0 0 | 3 -> decl ~law:Every 0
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
  | Some w when k >= 10 && List.assoc_opt bare sys = Some (PRet None) -> prog [] w
  | Some w when k >= 10 -> Attempt (prog [] w, fun r -> match r with Ok v -> Ret (Ok (v + 1)) | Refused _ -> Ret (Ok 0))
  | Some w -> prog [] w
  | None -> if k = 3 then every else Ret (Ok 0)
let lang sys = { improve; final; rule = rule_of sys; declare }

type said = Answer of int | Refusal | Open
let show_said = function Answer v -> Printf.sprintf "answer %d" v | Refusal -> "refused" | Open -> "undecided"
let show_fact f = match fact_of_code f with
  | Owned (b, n) -> if b = block_key 0 then Printf.sprintf "own0.%d" n else if b = block_key 1 then Printf.sprintf "own1.%d" n else "own?"
  | Made n -> Printf.sprintf "cell%d" n
let show_facts fs = "{" ^ String.concat ", " (List.map (fun (f, v) -> show_fact f ^ "=" ^ string_of_int v) fs) ^ "}"
let show_sys sys = String.concat "; " (List.map (fun (k, w) -> Printf.sprintf "%s := %s"
    (if k = 99 then "bare" else if k >= 10 then Printf.sprintf "block%d" (k - 10) else Printf.sprintf "q%d" k) (show w)) sys)

(* How a run ended: each block's verdict, the blocks' facts, and the log. *)
type ending = { verdicts : (int * said) list; owned : (int * int) list; waited : string list; clashes : string list }
let show_ending e =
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
          | Some (Gives (Ok v), _) -> if v >= 1 then Answer (v - 1) else Refusal
          | Some (Gives (Refused _), _) -> Refusal
          (* a conflict stops the block, which ends refused *)
          | Some (Stops (Conflict _), _) -> Refusal
          | _ -> Open in
      Some { verdicts = List.map (fun b -> (b, verdict b)) blocks; owned = owned_only e.facts; waited = []; clashes = [] }

(* ------------------------------------------------------------ M, every order *)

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
                          | Unmet (q, a) -> Some (Printf.sprintf "check q%d %d" q a) | Gave d -> Some (Printf.sprintf "gave %d" d) | Waited _ -> None) }

(* A state's fingerprint: its parts as bytes, closures with what they
   hold, each list sorted and each layer read as the facts it holds. *)
let fingerprint ?(log = true) (m : machine) =
  let s x = Marshal.to_string x [Marshal.Closures; Marshal.No_sharing] in
  let sorted f l = List.sort compare (List.map (fun x -> s (f x)) l) in
  let group g = { g with layer = latest g.layer; made = List.sort compare g.made } in
  Digest.string (s (sorted Fun.id m.tasks, sorted group m.groups, sorted Fun.id m.awaiting, sorted Fun.id m.items,
                    sorted Fun.id m.aside, List.sort compare m.verdicts,
                    if log then sorted Fun.id m.said else []))

(* `settled_stays` (rules/Independence.v): a step of a task outside a
   settled group, or of a group neither inside it nor around it, leaves
   it settled and with a step, or drops it with a group around it that
   failed. *)
let stays = ref (0, 0, None) and dropped_around = ref 0
let check_settled l sys (m : machine) =
  let settled m g = Engine.settled0 l.improve l.final cells_of l.rule l.declare m g in
  let group_step m g = Engine.group_step l.improve l.final cells_of l.rule l.declare m g in
  let gs = List.filter (fun g -> g.gid <> []) m.groups in
  List.iter (fun g ->
      let g = g.gid in
      if settled m g && group_step m g <> None then begin
        let after m' =
          let runs, fails, first = !stays in
          let gone = not (List.exists (fun h -> h.gid = g) m'.groups) in
          if gone then incr dropped_around;
          let ok = gone || (settled m' g && group_step m' g <> None) in
          stays := (runs + 1, (if ok then fails else fails + 1), (if ok || first <> None then first else Some (show_sys sys))) in
        List.iteri (fun i t ->
            if not (Engine.within m t.group_of g) then
              match Engine.step_task l.improve l.final cells_of l.rule l.declare m i t with Some m' -> after m' | None -> ())
          m.tasks;
        List.iter (fun h ->
            let h = h.gid in
            if h <> g && not (Engine.within m h g) && not (Engine.within m g h) then
              match group_step m h with Some m' -> after m' | None -> ()) gs
      end) gs

(* Local confluence (rules/Independence.v, `local_confluence`): any two
   steps enabled at a machine meet within one more step each, the log
   left out. *)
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
  if List.exists (fun h' -> h'.kind = Trial && h'.up = h.gid && not (List.exists (fun h0 -> h0.gid = h'.gid) m.groups)) m'.groups
  then "open a trial"
  else match h.main, h.kind, after with
    | Some (Refused _), _, _ -> "give a refusal"
    | Some (Ok _), Trial, _ -> "keep a trial"
    | Some (Ok _), Round _, Some _ -> "start a round again"
    | Some (Ok _), Round _, None -> "keep a round"
    | _, _, Some _ when List.length m'.items < List.length m.items -> "choose an item"
    | Some (Ok _), _, None when List.length m'.said = List.length m.said -> "keep a group"
    | _ -> "refuse a stuck group"
let labelled l (m : machine) =
  let ts = List.concat (List.mapi (fun i t ->
      match Engine.step_task l.improve l.final cells_of l.rule l.declare m i t with
      | Some m' -> [ (task_step m t m', t.group_of, m') ] | None -> []) m.tasks) in
  let gs = List.concat_map (fun h -> if h.gid = [] then [] else
      match Engine.group_step l.improve l.final cells_of l.rule l.declare m h.gid with
      | Some m' -> [ ("group: " ^ group_step_kind m h m', h.gid, m') ] | None -> []) m.groups in
  ts @ gs

(* Each class of pair: the two kinds, how their groups stand, and how
   the two steps met: already equal, one step on one side only, one step
   each. *)
let classes : (string * string * string, (int array * string option array)) Hashtbl.t = Hashtbl.create 64
let classify l sys (m : machine) =
  let steps = labelled l m in
  let next m' = Engine.enabled l.improve l.final cells_of l.rule l.declare m' in
  let fp = fingerprint ~log:false in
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
let check_confluence l sys m es =
  if Sys.getenv_opt "CLASSES" <> None then classify l sys m;
  let next m = Engine.enabled l.improve l.final cells_of l.rule l.declare m in
  let reach m' = fingerprint ~log:false m' :: List.map (fingerprint ~log:false) (next m') in
  let reached = List.map reach es in
  (* every machine within [k] steps of [m'], by fingerprint *)
  let within_steps k m' =
    let seen = Hashtbl.create 64 in
    let rec go d ms = if d <= k then begin
        let fresh = List.filter (fun x -> let f = fingerprint ~log:false x in
                                          if Hashtbl.mem seen f then false else (Hashtbl.add seen f (); true)) ms in
        go (d + 1) (List.concat_map next fresh) end in
    go 0 [ m' ]; seen in
  let es_a = Array.of_list es in
  List.iteri (fun i a -> List.iteri (fun j b ->
      if i < j then begin
        let pairs, fails, first = !confluence in
        let meet = List.exists (fun x -> List.mem x b) a in
        if not meet then begin
          let rec find k = if k > 12 then 13 else
              let sa = within_steps k es_a.(i) and sb = within_steps k es_a.(j) in
              if Hashtbl.fold (fun f () acc -> acc || Hashtbl.mem sb f) sa false then k else find (k + 1) in
          let k = find 2 in farther.(k) <- farther.(k) + 1
        end;
        confluence := (pairs + 1, (if meet then fails else fails + 1),
                       (if meet || first <> None then first else Some (show_sys sys)))
      end) reached) reached;
  ignore m

(* What no machine reached may hold: two groups of one name, a hole made
   by two groups, a block's try open after the block has left. *)
let broken = ref (0, 0, None)
let check_invariants name (m : machine) =
  let ids = List.map (fun g -> g.gid) m.groups in
  let holes = List.concat_map (fun g -> g.made) m.groups in
  let open_tries = List.filter_map (fun g -> match g.kind with Try b -> Some b | _ -> None) m.groups in
  let left_ = List.map (fun (q, _) -> key_of q []) m.verdicts in
  let ok = List.length (List.sort_uniq compare ids) = List.length ids
           && List.length (List.sort_uniq compare holes) = List.length holes
           && not (List.exists (fun b -> List.mem b left_) open_tries) in
  let runs, fails, first = !broken in
  broken := (runs + 1, (if ok then fails else fails + 1), (if ok || first <> None then first else Some (Lazy.force name)))

let cap = 1_000_000
(* Every ending of every order, and whether the search was cut short. *)
let rec explore sys blocks order start = explore_with (lang sys) (lazy (show_sys sys)) sys blocks order start
and explore_with l name sys blocks order start =
  let m0 = Engine.conductor (List.map block_kind order) start (answered start) in
  let seen = Hashtbl.create 256 and ends = ref [] and cut = ref false in
  let rec go m depth =
    if depth > 2000 || Hashtbl.length seen >= cap then cut := true
    else begin
      let k = fingerprint m in
      if not (Hashtbl.mem seen k) then begin
        Hashtbl.add seen k ();
        check_invariants name m;
        match Engine.enabled l.improve l.final cells_of l.rule l.declare m with
        | [] -> let e = ending_of blocks m in if not (List.mem e !ends) then ends := e :: !ends
        | es ->
            if Sys.getenv_opt "CONFLUENCE" <> None then begin check_confluence l sys m es; check_settled l sys m end;
            List.iter (fun m' -> go m' (depth + 1)) es
      end
    end in
  go m0 0;
  (List.rev !ends, !cut, Hashtbl.length seen)

(* One order: the first step enabled each time. *)
let run_m sys blocks order start =
  let l = lang sys in
  let m0 = Engine.conductor (List.map block_kind order) start (answered start) in
  ending_of blocks (Engine.run l.improve l.final cells_of l.rule l.declare 100000 (fun _ -> 0) m0)

(* ------------------------------------------------------------ the criteria *)

type tally = { mutable runs : int; mutable fails : int; mutable first : string option }
let tally () = { runs = 0; fails = 0; first = None }
let note t ok m = t.runs <- t.runs + 1; if not ok then begin t.fails <- t.fails + 1; if t.first = None then t.first <- Some (Lazy.force m) end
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

let check_system sys =
  let blocks = [0; 1] in
  let ends, was_cut, n = explore sys blocks [0; 1] [] in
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
      note c5 (List.for_all (fun e -> List.for_all (fun (_, v) -> v <> Open) e.verdicts) ends) (all Fun.id);
      (* A *)
      (match run_a sys blocks [0; 1] [] with
       | Some a ->
           note c5a (List.for_all (fun (_, v) -> v <> Open) a.verdicts) (lazy (show_sys sys ^ "\n      " ^ show_ending a));
           List.iter2 (fun (_, va) (_, vm) ->
               match va, vm with
               | Open, Open -> ()
               | Open, _ -> incr decides_open
               | _, Open -> incr leaves_open
               | _ -> incr both;
                   if va <> vm then begin
                     (* where Design.v, the check written after the ask, gives what M gives *)
                     let follows_text = match check_after_ask (List.assoc (block_kind 0) sys) with
                       | Some w0 -> (match run_a ((block_kind 0, w0) :: List.remove_assoc (block_kind 0) sys) blocks [0; 1] [] with
                                     | Some a' -> a'.verdicts = e.verdicts | None -> false)
                       | None -> false in
                     if follows_text then begin
                       incr text_order;
                       if !first_text = None then
                         first_text := Some (Printf.sprintf "%s\n      A: %s\n      M: %s" (show_sys sys) (show_ending a) (show_ending e))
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
       Printf.printf "  %-52s %9d states, %5d failures\n" "names one group each, holes one maker, no try after leaving" runs fails;
       match first with Some m -> Printf.printf "    smallest: %s\n" m | None -> ());
  (match !confluence with
   | (0, _, _) -> ()
   | (pairs, fails, first) ->
       Printf.printf "  %-52s %9d pairs, %6d failures\n" "local confluence: two steps meet in one each" pairs fails;
       if fails > 0 then
         Printf.printf "    of those, met within k steps each (k = 2..12, then not within 12): %s\n"
           (String.concat " " (List.map (fun k -> string_of_int farther.(k)) [2;3;4;5;6;7;8;9;10;11;12;13]));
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
  match !first_diff with Some m -> Printf.printf "  smallest difference: %s\n" m | None -> ()

(* ------------------------------------------------------------ programs by hand *)

let ok v = PRet (Some v)
let named : (string * system) list = [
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
]

(* #1039's programs (rules/Reach.v over Machine.v at 5abf4e5c), in its
   own language: facts told once, none final. *)
let reach : (string * lang * int list) list =
  let join_eq _ a b = if a = b then Some a else None in
  let declare q = if q = block_kind 0 then decl ~assumed:0 0 else { (decl 0) with join_of = (fun _ _ -> None) } in
  let tried = Attempt (Ask (Final (Made 0), fun r -> Ret r), fun r -> Ret r) in
  [ "a question that asks itself makes a check (run_twice)",
    { improve = join_eq; final = (fun _ _ -> false); declare;
      rule = (fun q -> if q = block_kind 0 then Check (2, [], 0, Ret (Ok 1)) else tried) }, [0];
    "a block's question asks itself, and its try makes a hole (made_twice)",
    { improve = join_eq; final = (fun _ _ -> false); declare;
      rule = (fun _ -> Attempt (Ask (NewCell Hole, fun _ -> Ret (Ok 0)), fun _ -> Ret (Ok 1))) }, [0];
    "one block asked twice (two_tries)",
    { improve = join_eq; final = (fun _ _ -> false); declare = (fun _ -> { (decl 0) with join_of = (fun _ _ -> None) });
      rule = (fun _ -> tried) }, [0; 0] ]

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
  Printf.printf "\nnames one group each, holes one maker, no try after leaving: %d states, %d failures%s\n" runs fails
    (match first with Some m -> "; first in: " ^ m | None -> "")

(* ------------------------------------------------------------ sweeps *)

let rec mentions k = function
  | PAsk (QRuled j, a, b) -> j = k || mentions k a || mentions k b
  | PAsk (_, a, b) | PAttempt (a, _, b) | PPut (_, a, b) | PDefine (_, a, b) -> mentions k a || mentions k b
  | PTell (_, _, c) -> mentions k c
  | PCheck (j, _, c) | PCheckIn (j, _, c) -> j = k || mentions k c
  | PRet _ | PRefuse _ -> false
let rec mentions_attempt k = function
  | PAttempt (b, c, d) -> mentions k b || mentions_attempt k c || mentions_attempt k d
  | PAsk (_, a, b) | PPut (_, a, b) | PDefine (_, a, b) -> mentions_attempt k a || mentions_attempt k b
  | PTell (_, _, c) | PCheck (_, _, c) | PCheckIn (_, _, c) -> mentions_attempt k c
  | PRet _ | PRefuse _ -> false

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

let () =
  if Array.length Sys.argv > 1 && Sys.argv.(1) = "named" then run_named ()
  else begin
    let name = if Array.length Sys.argv > 1 then Sys.argv.(1) else "verbs" in
    let roles = (List.assoc name sweeps) () in
    let defaults = List.filter (fun (k, _) -> not (List.mem_assoc k roles))
        [ (block_kind 0, [ PRet (Some 0) ]); (block_kind 1, [ PRet (Some 0) ]); (0, [ PRet (Some 0) ]); (1, [ PRet (Some 0) ]);
          (2, [ PRet (Some 0) ]); (4, [ PRet (Some 0) ]) ] in
    let roles = roles @ defaults in
    Printf.printf "%s: %s\n%!" name (String.concat ", " (List.map (fun (k, ws) ->
        Printf.sprintf "%s %d" (if k >= 10 then Printf.sprintf "block%d" (k - 10) else Printf.sprintf "q%d" k) (List.length ws)) roles));
    if Array.length Sys.argv > 2 && Sys.argv.(2) = "count" then
      Printf.printf "%d systems\n" (List.fold_left (fun n (_, ws) -> n * List.length ws) 1 roles)
    else begin
      List.iter check_system (product roles);
      report ()
    end
  end
