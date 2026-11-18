(* A bounded exhaustive search of the design for counterexamples: evidence,
   not proof. Every program up to a size, over a small alphabet, run by
   the design's own evaluator (DBounds.v, `go`, extracted), and checked
   against the statements of rules/Persistence.v and the order of blocks.
   The first failure of each check is the smallest, since programs come in
   order of size. *)
open Engine
open Lang

let fuel = ref 300

(* ------------------------------------------------------------ the language *)

(* A block's facts join by the greatest (0 < 1 < 2), final at 2; a cell's
   fact is told once (its join refuses another value), every value final. *)
(* With the environment variable BROKEN set, a block's facts join by the
   last value told, which breaks the join's laws: a run of the search with
   it shows that the checks can fail. *)
let broken = Sys.getenv_opt "BROKEN"
let improve f a b = match fact_of_code f with
  | Owned _ -> if broken = Some "join" then Some b else Some (max a b)
  | Made _ -> if a = b then Some a else None
(* With BROKEN=final, a block's fact is final at 1 only: not closed upward. *)
let final f v = match fact_of_code f with Owned _ -> if broken = Some "final" then v = 1 else v >= 2 | Made _ -> true
let cells_of v = if v >= Codes.offset then [v] else []
let decl stage = { law_of = One; join_of = (fun a b -> Some (max a b)); passes = (fun _ -> true); assumed = None; stage }
(* Questions 0 and 2 propagate; question 1 is of a later stage; blocks
   10 and 11. *)
let declare k = if k = 1 then decl 1 else decl 0

(* A system: the rule of each question kind. A block's rule is its try:
   an attempt of its work, whose verdict is the block's answer (Ok v + 1
   where the work gave Ok v, 0 where it refused). *)
type system = (int * p) list
let rule (sys : system) k =
  match List.assoc_opt k sys with
  | Some w when k >= 10 -> Attempt (prog [] w, fun r -> match r with Ok v -> Ret (Ok (v + 1)) | Refused _ -> Ret (Ok 0))
  | Some w -> prog [] w
  | None -> Ret (Ok 0)

let go sys t s = Engine.go improve final cells_of (rule sys) declare false !fuel t s

let show_sys (sys : system) = String.concat "; " (List.map (fun (k, w) -> Printf.sprintf "q%d := %s" k (show w)) sys)

(* ------------------------------------------------------------ reading results *)

let show_outcome = function
  | Gives (Ok v) -> Printf.sprintf "Ok %d" v
  | Gives (Refused d) -> Printf.sprintf "Refused %d" d
  | Stops (Waits f) -> Printf.sprintf "Waits %d" f
  | Stops Bounded -> "Bounded"
  | Stops (Conflict (a, b, _)) -> Printf.sprintf "Conflict %d %d" a b

let show_fact f = match fact_of_code f with
  | Owned (b, n) -> if b = block_key 0 then Printf.sprintf "own0.%d" n else if b = block_key 1 then Printf.sprintf "own1.%d" n else Printf.sprintf "own?%d.%d" b n
  | Made n -> Printf.sprintf "cell%d" n
let latest (fs : (int * int) list) =
  List.fold_left (fun acc (f, v) -> if List.mem_assoc f acc then acc else (f, v) :: acc) [] fs |> List.sort compare
let show_facts fs = "{" ^ String.concat ", " (List.map (fun (f, v) -> show_fact f ^ "=" ^ string_of_int v) (latest fs)) ^ "}"
let find fs f = Engine.find fs f

let is_conflict = function Stops (Conflict _) -> true | _ -> false

(* ------------------------------------------------------------ bookkeeping *)

type check = { name : string; mutable instances : int; mutable failures : int; mutable first : string option }
let check name = { name; instances = 0; failures = 0; first = None }
let fail c msg = c.failures <- c.failures + 1; if c.first = None then c.first <- Some msg
let checks = ref []
let new_check name = let c = check name in checks := !checks @ [c]; c

let stuck = new_check "the evaluator gives an outcome (no stuck path)"
let budget = new_check "a limit only refuses (n and 2n agree, 1 in 16)"
let hole_wait = new_check "no run waits on a hole nothing holds"
let pmono = new_check "(P-mono) persistence"
let pexact = new_check "(P-exact) persistence_exact"
let wake_order = new_check "(W) waking_order_free"
let blocks_order = new_check "(B) the order of blocks"

(* What the runs did, so that a search that found nothing can be seen to
   have run something: outcomes by kind, and runs that told a fact. *)
let seen : (string, int) Hashtbl.t = Hashtbl.create 16
let note k = Hashtbl.replace seen k (1 + try Hashtbl.find seen k with Not_found -> 0)

(* The budget is checked again at twice the fuel on one run in sixteen. *)
let sample = ref 0

(* Run, and check the evaluator's own properties on the way. *)
let run_checked sys t s =
  match go sys t s with
  | None -> stuck.instances <- stuck.instances + 1; fail stuck (show_sys sys); None
  | Some (o, s1) as r ->
      stuck.instances <- stuck.instances + 1;
      note (match o with Gives (Ok _) -> "answered" | Gives (Refused _) -> "refused" | Stops (Waits _) -> "waits"
                        | Stops (Conflict _) -> "conflict" | Stops Bounded -> "bounded");
      if List.length (latest s1.facts) > List.length (latest s.facts) then note "told a new fact";
      if s1.waiting <> [] then note "ended keeping a check";
      incr sample;
      (match o with
       | Stops Bounded -> ()
       | _ when !sample mod 16 <> 0 -> ()
       | _ ->
           budget.instances <- budget.instances + 1;
           let f0 = !fuel in fuel := 2 * f0;
           (match go sys t s with
            | Some (o', s1') when o' = o && latest s1'.facts = latest s1.facts -> ()
            | _ -> fail budget (show_sys sys));
           fuel := f0);
      ignore s1; r

(* ------------------------------------------------------------ states *)

(* Facts over the blocks' first facts, each absent or at 0, 1 or 2. *)
let owned_facts = [Owned (block_key 0, 0); Owned (block_key 0, 1); Owned (block_key 1, 0)]
let rec fact_sets = function
  | [] -> [[]]
  | f :: rest ->
      let r = fact_sets rest in
      r @ List.concat_map (fun v -> List.map (fun l -> (fact_code f, v) :: l) r) [0; 1; 2]

let state facts place open0 mark = { facts; place; scope = []; forces = []; open0; waiting = []; mark }

(* Inside block 0's try, at its first step and three steps on. *)
let inside_block facts p = state facts p [ (block_key 0, None) ] [1; 0]

(* t above s: each fact at least as high, and maybe a fact s lacks. *)
let aboves sfacts =
  let options (f, v) = List.filter (fun w -> w >= v) [0; 1; 2] |> List.map (fun w -> (f, w)) in
  let rec go = function [] -> [[]] | x :: rest -> let r = go rest in List.concat_map (fun y -> List.map (fun l -> y :: l) r) (options x) in
  let lifted = go (latest sfacts) in
  let missing = List.filter (fun f -> not (List.mem_assoc (fact_code f) sfacts)) owned_facts in
  List.concat_map (fun l -> l :: List.concat_map (fun f -> List.map (fun v -> (fact_code f, v) :: l) [0; 1; 2]) missing) lifted

let up f v w = improve f v w = Some w
let improved s t = List.for_all (fun (f, v) -> match find t f with Some w -> up f v w | None -> false) (latest s)
let same_frame (s : state) (t : state) = s.place = t.place && s.scope = t.scope && s.forces = t.forces && s.open0 = t.open0 && s.mark = t.mark

(* ------------------------------------------------------------ the checks *)

(* (P-mono): q asked from s answers r and keeps nothing new; from any t
   above s holding the same facts of holes made under the question's
   place, it answers r ending above, or conflicts. The search's t adds
   only blocks' facts, so `fresh_under` holds. *)
let test_pmono sys q s =
  match run_checked sys (TRun (Ask (Ruled (q, []), fun r -> Ret r))) s with
  | Some (Gives r, s1) when s1.waiting = s.waiting ->
      List.iter (fun tf ->
          let t = { s with facts = tf } in
          if improved s.facts tf then begin
            pmono.instances <- pmono.instances + 1;
            match run_checked sys (TRun (Ask (Ruled (q, []), fun r -> Ret r))) t with
            | Some (Stops Bounded, _) | None -> ()
            | Some (o, t1) ->
                let ok = (o = Gives r && improved s1.facts t1.facts && same_frame s1 t1 && s1.waiting = t1.waiting) || is_conflict o in
                if not ok then
                  fail pmono (Printf.sprintf "%s\n    asked q%d from s %s gives %s ending %s;\n    from t %s gives %s ending %s"
                                (show_sys sys) q (show_facts s.facts) (show_outcome (Gives r)) (show_facts s1.facts)
                                (show_facts tf) (show_outcome o) (show_facts t1.facts))
          end) (aboves s.facts)
  | _ -> ()

(* (P-exact): block b asked at the top; t is s with others' facts, final. *)
let test_pexact sys bi s =
  let b = block_key bi in
  let ask = TRun (Ask (Ruled (block_kind bi, []), fun r -> Ret r)) in
  match run_checked sys ask s with
  | Some (o, s1) when (match o with Gives _ -> s1.waiting = s.waiting | Stops (Conflict _) -> true | _ -> false) ->
      let others = List.filter (fun f -> match f with Owned (b', _) -> b' <> b | _ -> false) owned_facts
                   |> List.filter (fun f -> find s.facts (fact_code f) = None) in
      let rec subsets = function [] -> [[]] | x :: r -> let rr = subsets r in rr @ List.map (fun l -> x :: l) rr in
      List.iter (fun extra ->
          if extra <> [] then begin
            let t = { s with facts = List.map (fun f -> (fact_code f, 2)) extra @ s.facts } in
            pexact.instances <- pexact.instances + 1;
            match run_checked sys ask t with
            | Some (Stops Bounded, _) | None -> ()
            | Some (o', t1) ->
                let keys = List.sort_uniq compare (List.map fst (s1.facts @ t.facts @ t1.facts)) in
                let ends = List.for_all (fun f ->
                    find t1.facts f = (match find s1.facts f with Some v -> Some v | None -> find t.facts f)) keys in
                if not (o' = o && same_frame s1 t1 && s1.waiting = t1.waiting && ends) then
                  fail pexact (Printf.sprintf "%s\n    block %d from s %s gives %s ending %s;\n    from t %s gives %s ending %s"
                                 (show_sys sys) bi (show_facts s.facts) (show_outcome o) (show_facts s1.facts)
                                 (show_facts t.facts) (show_outcome o') (show_facts t1.facts))
          end) (subsets others)
  | _ -> ()

let rec permutations = function
  | [] -> [[]]
  | l -> List.concat_map (fun x -> List.map (fun r -> x :: r) (permutations (List.filter (fun y -> y != x) l))) l

(* (W): checks kept on facts, woken in every order from one state. *)
let test_wake sys s cs =
  let results = List.filter_map (fun order ->
      wake_order.instances <- wake_order.instances + 1;
      match run_checked sys (TWake order) s with
      | Some (Stops Bounded, _) | None -> None
      | Some (o, s1) -> Some (order, o, latest s1.facts)) (permutations cs) in
  match results with
  | [] -> ()
  | (_, o0, f0) :: rest ->
      List.iter (fun (_, o, f) ->
          let ok = (o0 = Gives (Ok 0) && o = Gives (Ok 0) && f0 = f) || (is_conflict o0 && is_conflict o) in
          if not ok then
            fail wake_order (Printf.sprintf "%s\n    from %s, one order gives %s ending %s; another gives %s ending %s"
                               (show_sys sys) (show_facts s.facts) (show_outcome o0) (show_facts f0) (show_outcome o) (show_facts f)))
        rest

(* (B): the conductor checks each block's question, in no frame, in either
   order; both end at the same outcome, facts and kept checks. *)
let conduct order = List.fold_right (fun b k -> Check (block_kind b, [], 0, k)) order (Ret (Ok 0))
let test_blocks sys =
  let one order = run_checked sys (TRun (conduct order)) at_start in
  blocks_order.instances <- blocks_order.instances + 1;
  match one [0; 1], one [1; 0] with
  | Some (Stops Bounded, _), _ | _, Some (Stops Bounded, _) | None, _ | _, None -> ()
  | Some (o1, e1), Some (o2, e2) ->
      let kept e = List.sort compare (List.map (fun c -> (c.of_question, c.on)) e.waiting) in
      if not (o1 = o2 && latest e1.facts = latest e2.facts && kept e1 = kept e2) then
        fail blocks_order (Printf.sprintf "%s\n    order 0,1 gives %s ending %s; order 1,0 gives %s ending %s"
                             (show_sys sys) (show_outcome o1) (show_facts e1.facts) (show_outcome o2) (show_facts e2.facts))

(* A run that stops waiting on a hole that nothing in the end state
   mentions waits on what nothing can tell. *)
let test_hole_wait sys t s =
  match go sys t s with
  | Some (Stops (Waits f), s1) ->
      (match fact_of_code f with
       | Made n when fst (Codes.of_nat n) > 0 ->
           hole_wait.instances <- hole_wait.instances + 1;
           let mentions = List.exists (fun (_, v) -> v = n) s1.facts
                          || List.exists (fun c -> c.on = Some f || c.told_answer = n) s1.waiting in
           if not mentions then fail hole_wait (show_sys sys)
       | _ -> ())
  | Some (_, _) -> hole_wait.instances <- hole_wait.instances + 1
  | None -> ()

(* ------------------------------------------------------------ the search *)

let () =
  let size = try int_of_string Sys.argv.(1) with _ -> 3 in
  let small = try int_of_string Sys.argv.(2) with _ -> 2 in
  (* Which checks to run: all, or one of pmono, pexact, blocks, wake. *)
  let only = try Sys.argv.(3) with _ -> "all" in
  let phase name = only = "all" || only = name in
  let a = { blocks = 2; owned = 2; values = 3; kinds = [0; 1]; cells = true; wide = false } in
  let a_inner = { a with kinds = [] } in
  let mains = up_to a size in
  let inners = up_to a_inner small in
  let tiny = up_to a_inner 1 in
  Printf.printf "programs: %d of size <= %d; smaller: %d of size <= %d; checks: %s\n%!" (List.length mains) size (List.length inners) small only;
  let sets = fact_sets owned_facts in
  (* (P-mono): q0's rule from the main programs, q1's from the inner. *)
  if phase "pmono" then List.iter (fun w0 -> List.iter (fun w1 ->
      let sys = [ (0, w0); (1, w1) ] in
      List.iter (fun fs -> List.iter (fun p -> test_pmono sys 0 (inside_block fs p)) [[1; 0]; [3; 0]]) sets)
      tiny) mains;
  Printf.printf "P-mono done\n%!";
  (* (P-exact) and the hole: block 0's work from the main programs. *)
  if phase "pexact" then List.iter (fun w -> List.iter (fun w0 ->
      let sys = [ (block_kind 0, w); (0, w0) ] in
      List.iter (fun fs -> test_pexact sys 0 (state fs [0] [] [])) sets;
      test_hole_wait sys (TRun (conduct [0])) at_start) tiny) mains;
  Printf.printf "P-exact done\n%!";
  (* (B): block 0's work from the programs, block 1's from those of the
     smaller size, q0's rule of size 1. *)
  let works = up_to a small in
  if phase "blocks" then List.iter (fun w0 -> List.iter (fun w1 -> List.iter (fun r0 ->
      test_blocks [ (block_kind 0, w0); (block_kind 1, w1); (0, r0) ]) tiny) works) mains;
  Printf.printf "B done\n%!";
  (* (W): checks of q0 and q2, kept on blocks' facts, woken in every
     order, inside block 0's try. *)
  if phase "wake" then List.iter (fun w0 -> List.iter (fun w2 ->
      let sys = [ (0, w0); (2, w2) ] in
      List.iter (fun fs ->
          let pend q i a f = { of_question = q; told_answer = a; on = Some (fact_code f); at_scope = []; at_forces = [];
                               at_open = [ (block_key 0, None) ]; of_uses = []; at_place = [i; 1; 0] } in
          let f0 = Owned (block_key 0, 0) and f1 = Owned (block_key 0, 1) in
          List.iter (fun cs -> test_wake sys { (inside_block fs [4; 0]) with waiting = cs } cs)
            [ [pend 0 1 0 f0; pend 2 2 0 f0];
              [pend 0 1 1 f0; pend 2 2 0 f1];
              [pend 0 1 0 f0; pend 2 2 1 f0; pend 0 3 2 f1] ])
        sets) inners) mains;
  Printf.printf "W done\n\n%!";
  Printf.printf "runs: %s\n\n" (String.concat ", " (List.map (fun (k, n) -> Printf.sprintf "%s %d" k n)
    (List.sort compare (Hashtbl.fold (fun k n acc -> (k, n) :: acc) seen []))));
  List.iter (fun c ->
      Printf.printf "%-50s %9d instances, %6d failures\n" c.name c.instances c.failures;
      match c.first with Some m -> Printf.printf "  smallest: %s\n" m | None -> ()) !checks
