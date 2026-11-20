(* The three designs against the seven criteria, over every pair of
   blocks up to a size. Programs and the language are those of main.ml. *)
open Engine
open Lang
open Designs

let fuel = 300
let improve f a b = match fact_of_code f with Owned _ -> Some (max a b) | Made _ -> if a = b then Some a else None
let final f v = match fact_of_code f with Owned _ -> v >= 2 | Made _ -> true
let cells_of v = if v >= Codes.offset then [v] else []
let decl stage = { law_of = One; join_of = (fun a b -> Some (max a b)); passes = (fun _ -> true); assumed = None; stage }
let declare k = if k = 1 then decl 1 else decl 0

(* A block's rule is its try; its answer says how the try ended: 0 a
   refusal, v + 1 an answer v. *)
let rule_of (sys : (int * p) list) k =
  match List.assoc_opt k sys with
  | Some w when k >= 10 -> Attempt (prog [] w, fun r -> match r with Ok v -> Ret (Ok (v + 1)) | Refused _ -> Ret (Ok 0))
  | Some w -> prog [] w
  | None -> Ret (Ok 0)
let lang sys = { improve; final; whole = (fun _ -> false); rule = rule_of sys; declare }

(* A verdict, read alike in every design: refused, or the work's answer. *)
type said = Answer of int | Refusal | Open
let said = function Decided v when v >= 1 -> Answer (v - 1) | Decided _ -> Refusal | Undecided -> Open
let show_said = function Answer v -> Printf.sprintf "answer %d" v | Refusal -> "refused" | Open -> "undecided"

(* ------------------------------------------------------------ A, conducted *)

let conduct_order order = List.fold_right (fun b k -> Check (block_kind b, [], 0, k)) order (Ret (Ok 0))
let conduct_a sys blocks order start : ended option =
  let l = lang sys in
  let s0 = { at_start with facts = start } in
  Codes.steps := 0;
  match Engine.go improve final cells_of l.rule declare false fuel (TRun (conduct_order order)) s0 with
  | None | Some (Stops Bounded, _) -> None
  | Some (_, e) ->
      let steps = !Codes.steps in
      let verdict b =
        if List.exists (fun c -> c.of_question = block_kind b) e.waiting then Undecided
        else match Engine.go improve final cells_of l.rule declare false fuel (TRun (Ask (Ruled (block_kind b, []), fun r -> Ret r))) e with
          | Some (Gives (Ok v), _) -> Decided v
          | _ -> Undecided in
      Some { verdicts = List.map (fun b -> (b, verdict b)) blocks; owned = owned_only e.facts;
             report = List.map (fun b -> (b, None)) blocks; steps; waits = List.length e.waiting }

let variant = function
  | "B1" -> { B.plain with b1 = true } | "B2" -> { B.plain with b2 = true } | "B3" -> { B.plain with b3 = true } | _ -> B.plain
let conduct_b ?pick ?(d = "B") sys blocks order start = Some (B.conduct ?pick ~v:(variant d) (lang sys) blocks order start)
let conduct_c sys blocks order start = Some (C.conduct (lang sys) blocks order start)
let conduct_m ?pick sys blocks order start = Some (M.conduct ?pick (lang sys) cells_of blocks order start)

(* ------------------------------------------------------------ the criteria *)

type tally = { mutable runs : int; mutable fails : int; mutable first : string option }
let tally () = { runs = 0; fails = 0; first = None }
let fail t m = t.fails <- t.fails + 1; if t.first = None then t.first <- Some m
let show_fact f = match fact_of_code f with
  | Owned (b, n) -> if b = block_key 0 then Printf.sprintf "own0.%d" n else if b = block_key 1 then Printf.sprintf "own1.%d" n else "own?"
  | Made n -> Printf.sprintf "cell%d" n
let show_facts fs = "{" ^ String.concat ", " (List.map (fun (f, v) -> show_fact f ^ "=" ^ string_of_int v) fs) ^ "}"
let show_sys sys = String.concat "; " (List.map (fun (k, w) -> Printf.sprintf "%s := %s"
    (if k >= 10 then Printf.sprintf "block%d" (k - 10) else Printf.sprintf "q%d" k) (show w)) sys)
let show_ended e =
  Printf.sprintf "%s; facts %s" (String.concat ", " (List.map (fun (b, v) -> Printf.sprintf "block%d %s" b (show_said (said v))) e.verdicts))
    (show_facts e.owned)

let designs = [ "A"; "M"; "B"; "B1"; "B2"; "B3"; "C" ]
let is_b d = d = "M" || (String.length d >= 1 && d.[0] = 'B')
let criteria = [ "2 blocks in any order"; "3 ready work in any order"; "4 more facts change no answer";
                 "5 nothing waits on what nothing provides"; "7 a refusal says what, alike" ]
let table = Hashtbl.create 16
let t d c = match Hashtbl.find_opt table (d, c) with Some x -> x | None -> let x = tally () in Hashtbl.replace table (d, c) x; x
let undecided = Hashtbl.create 4
let note_undecided d e = if List.exists (fun (_, v) -> v = Undecided) e.verdicts then
    Hashtbl.replace undecided d (1 + try Hashtbl.find undecided d with Not_found -> 0)
type versus = { mutable both : int; mutable differ : int; mutable first_diff : string option;
                mutable decides_open : int; mutable leaves_open : int; mutable answers_refused : int }
let versus = Hashtbl.create 8
let vs d = match Hashtbl.find_opt versus d with
  | Some x -> x
  | None -> let x = { both = 0; differ = 0; first_diff = None; decides_open = 0; leaves_open = 0; answers_refused = 0 } in
            Hashtbl.replace versus d x; x

let run_design d sys blocks order start =
  match d with "A" -> conduct_a sys blocks order start | "C" -> conduct_c sys blocks order start
  | "M" -> conduct_m sys blocks order start | d -> conduct_b ~d sys blocks order start

let check_system sys =
  let blocks = [0; 1] in
  let results = List.map (fun d -> (d, run_design d sys blocks [0; 1] [], run_design d sys blocks [1; 0] [])) designs in
  List.iter (fun (d, e1, e2) ->
      match e1, e2 with
      | Some e1, Some e2 ->
          note_undecided d e1;
          (* 2 *)
          let c2 = t d (List.nth criteria 0) in c2.runs <- c2.runs + 1;
          let same = List.map (fun (b, v) -> (b, said v)) e1.verdicts = List.map (fun (b, v) -> (b, said v)) e2.verdicts
                     && e1.owned = e2.owned in
          if not same then fail c2 (Printf.sprintf "%s\n      order 0,1: %s\n      order 1,0: %s" (show_sys sys) (show_ended e1) (show_ended e2));
          (* 5: a block left undecided where the other is decided waits on
             what nothing can provide *)
          let c5 = t d (List.nth criteria 3) in c5.runs <- c5.runs + 1;
          let open_ = List.filter (fun (_, v) -> v = Undecided) e1.verdicts in
          if List.length open_ = 1 then fail c5 (Printf.sprintf "%s\n      %s" (show_sys sys) (show_ended e1));
          (* 7 *)
          let c7 = t d (List.nth criteria 4) in
          if d <> "A" then begin
            c7.runs <- c7.runs + 1;
            if e1.report <> e2.report then fail c7 (Printf.sprintf "%s" (show_sys sys))
          end
      | _ -> ()) results;
  (* 3, for each B: the ready work in other orders *)
  List.iter (fun d -> if is_b d then
  let conduct ?pick () = if d = "M" then conduct_m ?pick sys blocks [0; 1] [] else conduct_b ~d ?pick sys blocks [0; 1] [] in
  (match conduct () with
   | Some e ->
       List.iter (fun pick ->
           let c3 = t d (List.nth criteria 1) in c3.runs <- c3.runs + 1;
           match conduct ~pick () with
           | Some e' -> if List.map (fun (b, v) -> (b, said v)) e.verdicts <> List.map (fun (b, v) -> (b, said v)) e'.verdicts || e.owned <> e'.owned
               then fail c3 (Printf.sprintf "%s\n      first ready first: %s\n      other: %s" (show_sys sys) (show_ended e) (show_ended e'))
           | None -> ()) [ (fun n -> n - 1); (fun n -> if n > 1 then 1 else 0) ]
   | None -> ())) designs;
  (* 4: block 0 alone, then with block 1's facts there, final *)
  List.iter (fun d ->
      match run_design d sys [0] [0] [] with
      | Some e when (match List.assoc 0 e.verdicts with Decided _ -> true | Undecided -> false) ->
          List.iter (fun extra ->
              let c4 = t d (List.nth criteria 2) in c4.runs <- c4.runs + 1;
              match run_design d sys [0] [0] extra with
              | Some e' -> if said (List.assoc 0 e.verdicts) <> said (List.assoc 0 e'.verdicts) then
                  fail c4 (Printf.sprintf "%s\n      alone: %s\n      with %s: %s" (show_sys sys) (show_ended e) (show_facts extra) (show_ended e'))
              | None -> ())
            [ [ (fact_code (Owned (block_key 1, 0)), 2) ]; [ (fact_code (Owned (block_key 1, 1)), 2) ] ]
      | _ -> ()) designs;
  (* A against each other design: where both decide, the same verdict;
     and what the other decides that A leaves undecided or refuses *)
  let a1 = List.assoc "A" (List.map (fun (d, e, _) -> (d, e)) results) in
  List.iter (fun (d, e, _) ->
      if d <> "A" then match a1, e with
        | Some ea, Some eo ->
            List.iter2 (fun (_, va) (_, vo) ->
                let x = vs d in
                (match va, vo with
                 | Undecided, Decided _ -> x.decides_open <- x.decides_open + 1
                 | Decided _, Undecided -> x.leaves_open <- x.leaves_open + 1
                 | Decided _, Decided _ ->
                     x.both <- x.both + 1;
                     if said va = Refusal && said vo <> Refusal then x.answers_refused <- x.answers_refused + 1;
                     if said va <> said vo then begin
                       x.differ <- x.differ + 1;
                       if x.first_diff = None then
                         x.first_diff <- Some (Printf.sprintf "%s\n      A: %s\n      %s: %s" (show_sys sys) (show_ended ea) d (show_ended eo))
                     end
                 | Undecided, Undecided -> ())) ea.verdicts eo.verdicts
        | _ -> ()) results

(* 6: block 0 does [k] steps of its own, then needs block 1's fact; the
   steps of the order where the fact comes late, less those where it is
   there from the start. *)
let late_cost () =
  let wait_after k =
    let rec prefix k = if k = 0 then PAsk (QFinal (Own (1, 0)), PRet (Some 0), PRet None) else PTell (Own (0, 0), Lit 0, prefix (k - 1)) in
    [ (block_kind 0, prefix k); (block_kind 1, PTell (Own (1, 0), Lit 2, PRet (Some 0))) ] in
  List.map (fun d ->
      (d, List.map (fun k ->
           let sys = wait_after k in
           match run_design d sys [0; 1] [0; 1] [], run_design d sys [0; 1] [1; 0] [] with
           | Some late, Some early -> late.steps - early.steps
           | _ -> -1) [0; 1; 2; 4; 8; 16])) designs

let () =
  let size = try int_of_string Sys.argv.(1) with _ -> 3 in
  let small = try int_of_string Sys.argv.(2) with _ -> 2 in
  let a = { blocks = 2; owned = 2; values = 3; kinds = [0; 1]; cells = true; wide = false } in
  let works = up_to a size and others = up_to a small and inner = up_to { a with kinds = [] } 1 in
  Printf.printf "block 0: %d programs of size <= %d; block 1: %d of size <= %d; q0: %d\n%!" (List.length works) size (List.length others) small (List.length inner);
  List.iter (fun w0 -> List.iter (fun w1 -> List.iter (fun r0 ->
      check_system [ (block_kind 0, w0); (block_kind 1, w1); (0, r0) ]) inner) others) works;
  List.iter (fun d ->
      Printf.printf "\n%s: undecided in %d systems\n" d (try Hashtbl.find undecided d with Not_found -> 0);
      List.iter (fun c ->
          let x = t d c in
          if x.runs > 0 then begin
            Printf.printf "  %-42s %9d runs, %6d failures\n" c x.runs x.fails;
            match x.first with Some m -> Printf.printf "    smallest: %s\n" m | None -> ()
          end) criteria) designs;
  List.iter (fun d -> if d <> "A" then begin
      let x = vs d in
      Printf.printf "\nA and %s: both decide %d verdicts, %d differ; %s decides %d A leaves undecided, leaves %d A decides; answers %d A refuses\n"
        d x.both x.differ d x.decides_open x.leaves_open x.answers_refused;
      match x.first_diff with Some m -> Printf.printf "  smallest difference: %s\n" m | None -> ()
    end) designs;
  Printf.printf "\n6 steps where the fact comes late less where it is there, after k steps of the block's own (k = 0 1 2 4 8 16):\n";
  List.iter (fun (d, l) -> Printf.printf "  %s: %s\n" d (String.concat " " (List.map string_of_int l))) (late_cost ())
