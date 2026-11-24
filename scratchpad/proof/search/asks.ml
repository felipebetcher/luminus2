(* `Asks [q1, …, qn]` as the engine would run it, against its derived form
   in Machine.v (kernel-on-machine/waiting-and-threads.md, L1).

   The primitive (P) is Machine.v's machine, extracted, with one more
   step, written here:
   - a task at `Asks` becomes n tasks, the i-th asking q_i at the place
     the i-th of n asks in turn would be asked at, in the asker's group,
     scope, contexts and questions open, and the asker parked at the place
     after the n-th, blocked on a name (no step tells a name, so it is
     stable, as a task blocked on a hole its own group made is);
   - a question's task that has its answer fills its slot; the one that
     fills the last puts the asker back, its continuation given the
     answers in the order of the questions.
   The derived form (D) is a program of Machine.v: for each question a
   hole made, put in a new slot of the scope, and a check of a wrapper
   question on the view of that slot and the question's own, whose rule
   asks the question and tells the hole a code of the answer; then the
   asker reads each hole final, in order, and goes on outside the slots.

   Both are run in every order of their steps. What must hold:
   - P ends alike in every order: one verdict for each block and one set
     of facts, but where a fault follows the order (`ends_alike`, which
     leaves the log out);
   - P's endings are D's: each block's verdict, the blocks' facts, what a
     stuck block waited on and what a refused block met. The names of
     cells differ between the two (D's questions run one level deeper and
     at other places, in the same order), so a cell is compared as a cell,
     and a system that joins two codes by their order is left out;
   - in every machine reached, of P and of D, no hole is made by two
     groups or twice by one (`places_fresh`, rules/Preserved.v): two runs
     of one question at once make different holes.

   ./asks named            the programs written by hand
   ./asks SWEEP            a sweep (below) *)
open Engine
open Lang
open Designs

(* ------------------------------------------------------------ the language *)

(* As wide.ml: a block's fact 0 joins by the greatest, final at 2; its fact
   1 by the union of bits, final at 3; a cell is told once. *)
let by_codes = ref false
let note_codes ~bits a b =
  let big v = v >= Codes.offset in
  if a <> b && ((big a && big b) || (bits && (big a || big b) && a <> 0 && b <> 0)) then by_codes := true
let improve f a b = match fact_of_code f with
  | Owned (_, 1) -> note_codes ~bits:true a b; Some (a lor b)
  | Owned _ -> note_codes ~bits:false a b; Some (max a b)
  | Made _ -> if a = b then Some a else None
let final f v = match fact_of_code f with Owned (_, 1) -> v = 3 | Owned _ -> v >= 2 | Made _ -> true
let cells_of v = if v >= Codes.offset then [ v ] else []
let decl ?assumed stage = { law_of = One; join_of = (fun a b -> note_codes ~bits:false a b; Some (max a b)); passes = (fun _ -> true); assumed; stage }

(* Questions: 0, 6 and 7 propagate; 1 is of stage 1; 2 assumes 0 of
   itself; 40 + q is the wrapper of q in the derived form; 60 to 63 are
   the sites of `Asks`. *)
let sites = [ (60, [ 6; 7 ]); (61, [ 6; 6 ]); (62, [ 7; 2 ]); (63, [ 6; 1 ]) ]
let declare k = match k with 1 -> decl 1 | 2 -> decl ~assumed:0 0 | _ -> decl 0

(* A result as one number, and a list of them: codes of the table, read
   back by it. *)
let enc = function Ok x -> Codes.to_nat (1, x) | Refused d -> Codes.to_nat (0, d)
let dec n = match Codes.of_nat n with (1, x) -> Ok x | (_, d) -> Refused d
let rec enc_list = function [] -> 0 | r :: rest -> Codes.to_nat (enc r, enc_list rest)
let rec dec_list n = if n < Codes.offset then [] else let r, rest = Codes.of_nat n in dec r :: dec_list rest

(* The wrapper of q: read the hole from slot 0 of its view, ask q on the
   rest of the view, tell the hole the answer's code. *)
let wrapper q us =
  Ask (ValueAt 0, fun r -> match r with
      | Ok c -> Ask (Ruled (q, List.mapi (fun i _ -> i + 1) us), fun a -> Tell (Made (c - 1), enc a, Ret (Ok 0)))
      | Refused _ -> Ret (Ok 0))

type mode = Primitive | Derived

(* With VARIANT=first_asked, the form the design first wrote: the asker
   asks the first question itself after checking the others, so the
   first runs at a place after theirs. *)
let first_asked = Sys.getenv_opt "VARIANT" = Some "first_asked"

(* The derived form of `Asks qs` on the view [us], at a scope of [sd]
   slots, going on with [k]. *)
let derived qs us sd k =
  let first, qs = if first_asked then (Some (List.hd qs), List.tl qs) else (None, qs) in
  let n = List.length qs in
  let rec make i holes =
    if i = n then
      let rec reads hs acc = match hs with
        | [] -> Ret (Ok (enc_list (List.rev acc)))
        | h :: rest -> Ask (Final (Made h), fun r -> match r with Ok v -> reads rest (dec v :: acc) | Refused _ -> Ret (Refused 0)) in
      (match first with
       | None -> reads (List.rev holes) []
       | Some q -> Ask (Ruled (q, us), fun r -> reads (List.rev holes) [ r ]))
    else
      let q = List.nth qs i in
      Ask (NewCell Hole, fun r -> match r with
          | Ok h -> Put (Define (0, h), Check (40 + q, (sd + i) :: us, 0, make (i + 1) (h :: holes)),
                         if i = 0 then (fun r -> match r with Ok v -> k (dec_list v) | Refused _ -> Ret (Refused 0)) else (fun r -> Ret r))
          | Refused _ -> Ret (Refused 0)) in
  make 0 []

(* A program of lang.ml, with QRuled of a site read as `Asks`; [sd] is the
   number of slots in scope. Answers all given: the continuation has each
   answer, the last first; else the first refusal's data. *)
let rec conv mode env sd p =
  let go = conv mode in
  match p with
  | PAsk (QRuled k, ok, no) when List.mem_assoc k sites ->
      let qs = List.assoc k sites in
      let kont rs = match List.find_opt (function Refused _ -> true | Ok _ -> false) rs with
        | Some (Refused d) -> go (d :: env) sd no
        | _ -> go (List.rev_map (function Ok x -> x | Refused _ -> 0) rs @ env) sd ok in
      (match mode with
       | Primitive -> Ask (Ruled (k, []), fun r -> match r with Ok h -> kont (dec_list h) | Refused _ -> Ret (Refused 0))
       | Derived -> derived qs [] sd kont)
  | PRet (Some v) -> Ret (Ok v)
  | PRet None -> Ret (Refused 0)
  | PAsk (q, ok, no) -> Ask (question env q, fun r -> match r with Ok x -> go (x :: env) sd ok | Refused d -> go (d :: env) sd no)
  | PTell (f, v, k) -> Tell (fact env f, value env v, go env sd k)
  | PCheck (q, v, k) -> Check (q, [], value env v, go env sd k)
  | PAttempt (b, ok, no) -> Attempt (go env sd b, fun r -> match r with Ok x -> go (x :: env) sd ok | Refused d -> go (d :: env) sd no)
  | PRefuse d -> Ret (Refused d)
  | PDefine (v, body, k) ->
      Put (Define (0, value env v), go env (sd + 1) body, fun r -> go ((match r with Ok x -> x | Refused d -> d) :: env) sd k)
  | PCheckIn (q, v, k) -> Check (q, [ 0 ], value env v, go env sd k)
  | PGive v -> Ret (Ok (value env v))
  | PRefuseOf v -> Ret (Refused (value env v))
  | PSame (a, b, yes, no) -> if value env a = value env b then go env sd yes else go env sd no
  | PCheckAt (q, l, v, k) -> Check (q, [ l ], value env v, go env sd k)
  | PDefineOr (v, body, ok, no) ->
      Put (Define (0, value env v), go env (sd + 1) body, fun r -> match r with Ok x -> go (x :: env) sd ok | Refused d -> go (d :: env) sd no)
  | PPut (pe, body, k) ->
      Put ((match pe with PBind -> Bind 0 | PContext -> Context (0, Some 1)), go env (match pe with PBind -> sd + 1 | PContext -> sd) body,
           fun r -> go ((match r with Ok x -> x | Refused d -> d) :: env) sd k)

type system = (int * p) list
let rule_of mode (sys : system) k =
  if k >= 40 && k < 60 then wrapper (k - 40) [] else
  if k >= 60 then Ret (Ok 0) else
  match List.assoc_opt k sys with
  | Some w when k >= 10 -> Attempt (conv mode [] 0 w, fun r -> match r with Ok v -> Ret (Ok (v + 1)) | Refused _ -> Ret (Ok 0))
  | Some w -> conv mode [] 0 w
  | None -> Ret (Ok 0)
let lang mode sys = { improve; final; whole = (fun _ -> None); rule = rule_of mode sys; declare }

(* ------------------------------------------------------------ the primitive *)

let rec advance_n n p = if n = 0 then p else advance_n (n - 1) (Engine.advance p)
let site_of (t : task0) = match t.prog_of with Ask (Ruled (k, _), _) when List.mem_assoc k sites -> Some k | _ -> None
(* A parked asker: blocked on a name whose code holds where it asked,
   how many questions, and the slots filled. *)
let park_code p n filled = Codes.to_nat (0, Codes.to_nat (777, Codes.to_nat (path_code p, Codes.to_nat (n, enc_list (List.map (fun (i, r) -> Ok (Codes.to_nat (i, enc r))) filled)))))
let park_of (t : task0) = match t.prog_of with
  | Ask (Final (Made c), k) ->
      (match Codes.of_nat c with
       | (0, x) when x >= Codes.offset ->
           (match Codes.of_nat x with
            | (777, y) -> let pc, rest = Codes.of_nat y in let n, fl = Codes.of_nat rest in
                Some (path_of_code pc, n, List.map (function Ok z -> let i, r = Codes.of_nat z in (i, dec r) | Refused _ -> assert false) (dec_list fl), k)
            | _ -> None)
       | _ -> None)
  | _ -> None

let primitive_step (m : machine) i (t : task0) k =
  let qs = List.assoc k sites in
  let n = List.length qs in
  let us = match t.prog_of with Ask (Ruled (_, us), _) -> us | _ -> [] in
  let kont = match t.prog_of with Ask (_, kont) -> kont | _ -> assert false in
  let questions = List.mapi (fun j q -> { t with prog_of = Ask (Ruled (q, us), fun r -> Ret r); stack = []; place_of = advance_n j t.place_of }) qs in
  let parked = { t with prog_of = Ask (Final (Made (park_code t.place_of n [])), kont); place_of = advance_n n t.place_of } in
  Engine.replace m i (questions @ [ parked ])

(* A question's task with its answer: its slot filled. *)
let fill (m : machine) i (t : task0) r =
  let m = Engine.replace m i [] in
  let found = List.find_map (fun (j, (u : task0)) -> match park_of u with
      | Some (p, n, filled, kont) when u.group_of = t.group_of || true ->
          let rec slot s = if s >= n then None else if advance_n (s + 1) p = t.place_of then Some s else slot (s + 1) in
          (match slot 0 with Some s when List.length (List.tl t.place_of) = List.length (List.tl p) -> Some (j, u, p, n, filled, kont, s) | _ -> None)
      | _ -> None) (List.mapi (fun j u -> (j, u)) m.tasks) in
  match found with
  | None -> m
  | Some (j, u, p, n, filled, kont, s) ->
      let filled = List.sort compare ((s, r) :: filled) in
      if List.length filled = n then Engine.replace m j [ { u with prog_of = kont (Ok (enc_list (List.map snd filled))) } ]
      else Engine.replace m j [ { u with prog_of = Ask (Final (Made (park_code p n filled)), kont) } ]

(* The step of the task at [i], if it can take one. *)
let step mode (l : lang) (m : machine) i (t : task0) =
  match mode, site_of t, t.prog_of, t.stack with
  | Primitive, Some k, _, _ -> Some (primitive_step m i t k)
  | Primitive, None, Ret r, [] -> Some (fill m i t r)
  | _ -> Engine.step_task l.improve l.final l.whole cells_of shape_of rebuild l.rule l.declare equate role_of run_at decided m i t

let fault (l : lang) (m : machine) = match Engine.moved_frozen l.improve l.whole m with
  | Some ((y, f), x) -> Some (Engine.faulted m (FedBack (f, y, x)))
  | None -> None

(* Every step enabled, as Machine.v's `enabled`, with the primitive's. *)
let enabled mode (l : lang) (m : machine) =
  match fault l m with
  | Some m' -> [ m' ]
  | None ->
      List.concat (List.mapi (fun i t -> Option.to_list (step mode l m i t)) m.tasks)
      @ List.concat_map (fun (h : group) -> if h.gid = [] then [] else
                            Option.to_list (Engine.group_step l.improve l.final l.whole cells_of shape_of rebuild l.rule l.declare equate role_of before run_at to_end decided m h.gid)) m.groups

(* A step of one task that no other step can see or touch: the order of
   steps is then reduced to taking it first (`explore`).
   The kinds: a reading of the scope or the contexts, a name made, a put,
   a question entered or answered by the asker's own open questions, a
   return to an asker, a check of stage 0 made, a check that agrees. Each
   is enabled in every machine that holds the task, and what it gives is
   a function of the task alone: it reads no layer, no group and no other
   task. A kind that opens a round, fails a check, or reads or tells a
   fact reaches outside the task; so the step is taken as local only
   where it is seen to have changed nothing but the task, replaced by
   tasks in its group. Every other step reads a task only through its
   group (to move it with a group kept, or drop it with a group that
   ends), or where a group that holds it steps, which no such group can
   do while the task can step: only a settled group freezes a fact for
   the tasks inside it, sets them aside for a trial, or reads what they
   wait on. *)
let local_kind (t : task0) = match t.prog_of, t.stack with
  | Ask ((Depth | TypeAt _ | ValueAt _ | KnownAt _ | InForce _ | NewCell Name), _), _ -> true
  | Ask (Ruled _, _), _ -> site_of t = None
  | Put _, _ | Check _, _ | Ret _, (Back _ :: _ | CheckOf _ :: _) -> true
  | _ -> false
let only_the_task (m : machine) (t : task0) (m' : machine) =
  m'.groups == m.groups && m'.awaiting == m.awaiting && m'.items == m.items && m'.aside == m.aside
  && m'.verdicts == m.verdicts && m'.said == m.said
  && List.for_all (fun (u : task0) -> u.group_of = t.group_of)
       (List.filteri (fun j _ -> j < List.length m'.tasks - List.length m.tasks + 1) m'.tasks)
let local_step mode (l : lang) (m : machine) =
  let rec first i = function
    | [] -> None
    | t :: rest ->
        match if local_kind t then step mode l m i t else None with
        | Some m' when only_the_task m t m' -> Some m'
        | _ -> first (i + 1) rest in
  first 0 m.tasks

(* ------------------------------------------------------------ endings *)

type said = Answer of int | Refusal | Open
let norm v = if v >= Codes.offset then -1 else v
let show_fact f = match fact_of_code f with
  | Owned (b, n) -> if b = block_key 0 then Printf.sprintf "own0.%d" n else if b = block_key 1 then Printf.sprintf "own1.%d" n else "own?"
  | Made _ -> "cell"
type ending = { verdicts : (int * said) list; owned : (int * int) list; waited : string list; clashes : string list; fault : bool }
let ending_of blocks (m : machine) =
  let block_of_key k = List.find_opt (fun b -> block_key b = k) blocks in
  let log f = List.sort compare (List.filter_map (fun (k, w) -> match block_of_key k, f w with
      | Some b, Some s -> Some (Printf.sprintf "block%d %s" b s) | _ -> None) m.said) in
  { verdicts = List.map (fun b -> (b, match List.assoc_opt (block_kind b) m.verdicts with
                                   | Some (Ok v) -> if v >= 1 then Answer (norm (v - 1)) else Refusal
                                   | Some (Refused _) -> Refusal | None -> Open)) blocks;
    owned = List.map (fun (f, v) -> (f, norm v)) (owned_only (match List.find_opt (fun (g : group) -> g.gid = []) m.groups with Some g -> g.layer | None -> []));
    waited = log (function Waited f -> Some (show_fact f) | _ -> None);
    clashes = log (function Clash (f, v) -> Some (Printf.sprintf "clash %s %d" (show_fact f) (norm v))
                          | Unmet (q, a) -> Some (Printf.sprintf "check q%d %d" q (norm a)) | Gave d -> Some (Printf.sprintf "gave %d" (norm d))
                          | Waited _ | FedBack _ | Twice _ -> None);
    fault = List.exists (fun (_, w) -> match w with FedBack _ | Twice _ -> true | _ -> false) m.said }
let show_said = function Answer v -> Printf.sprintf "answer %d" v | Refusal -> "refused" | Open -> "undecided"
let show_ending e =
  if e.fault then "fault" else
  Printf.sprintf "%s; facts {%s}%s%s" (String.concat ", " (List.map (fun (b, v) -> Printf.sprintf "block%d %s" b (show_said v)) e.verdicts))
    (String.concat ", " (List.map (fun (f, v) -> show_fact f ^ "=" ^ string_of_int v) e.owned))
    (if e.waited = [] then "" else "; waited " ^ String.concat ", " e.waited)
    (if e.clashes = [] then "" else "; met " ^ String.concat ", " e.clashes)

(* A state's fingerprint: the digest of each part as bytes (closures with
   what they hold), each list sorted, a layer read as the facts it holds.
   Two machines share it where their parts are equal as bytes. A part a
   step left alone is the same value in the next machine, so its digest
   is taken from the machine before, found by physical equality. *)
type parts = { p_tasks : (task0 * Digest.t) list; p_groups : (group * Digest.t) list; p_awaiting : (waiter * Digest.t) list;
               p_items : (item * Digest.t) list; p_aside : (set_aside * Digest.t) list }
let no_parts = { p_tasks = []; p_groups = []; p_awaiting = []; p_items = []; p_aside = [] }
let bytes x = Marshal.to_string x [ Marshal.Closures; Marshal.No_sharing ]
let digests before f l = List.map (fun x -> (x, match List.assq_opt x before with Some d -> d | None -> Digest.string (bytes (f x)))) l
let normal_group (g : group) =
  { g with layer = List.sort compare (List.sort_uniq compare (List.map fst g.layer) |> List.map (fun f -> (f, List.assoc f g.layer)));
           made = List.sort compare g.made }
let fingerprint before (m : machine) =
  let parts = { p_tasks = digests before.p_tasks Fun.id m.tasks; p_groups = digests before.p_groups normal_group m.groups;
                p_awaiting = digests before.p_awaiting Fun.id m.awaiting; p_items = digests before.p_items Fun.id m.items;
                p_aside = digests before.p_aside Fun.id m.aside } in
  let sorted l = List.sort compare (List.map snd l) in
  (Digest.string (bytes (sorted parts.p_tasks, sorted parts.p_groups, sorted parts.p_awaiting, sorted parts.p_items,
                         sorted parts.p_aside, List.sort compare m.verdicts, List.sort compare (List.map bytes m.said))),
   parts)

(* No hole made by two groups, or twice by one. *)
let holes_once (m : machine) =
  let all = List.concat_map (fun (g : group) -> g.made) m.groups in
  List.length all = List.length (List.sort_uniq compare all)

let cap = ref 400_000
exception Cut

(* With REDUCE=0 every enabled step is taken in every machine. *)
let reduce = ref (Sys.getenv_opt "REDUCE" <> Some "0")

(* Every ending of every order; whether a hole was made twice.

   Each machine reached is kept by its fingerprint, and one seen already
   is not explored again. Where a task can take a local step
   (`local_step`), that step alone is taken: a persistent set of one step
   (Godefroid, "Partial-Order Methods for the Verification of Concurrent
   Systems", 1996, chapter 4). Why that loses nothing: let t be the local
   step at s, and π a path from s that does not take it. The same steps
   run from s.t, with t's result in place of t, give the same machine but
   for that task, step by step, since no step of π reads it; once a step
   of π drops the task, the two paths meet. If π ends where nothing can
   step, the task is gone by then, as it could still step (a fault would
   be a step too). If π takes t,
   t moves to its front. So every ending reached from s is reached from
   s.t, and every set of groups, which is all that `holes_once` reads.
   Where t leads back to a machine on the path being explored, every step
   is taken, so that no step is put off around a cycle. The cost of a
   machine is its fingerprint and, where no task has a local step, one
   step of each task and group. *)
let explore mode sys =
  let l = lang mode sys in
  let m0 = Engine.conductor [ block_kind 0; block_kind 1 ] [] [] in
  let seen = Hashtbl.create 1024 and path = Hashtbl.create 64 and ends = ref [] and twice = ref false in
  let rec go m (k, parts) depth =
    if depth > 3000 || Hashtbl.length seen >= !cap then raise Cut;
    if not (Hashtbl.mem seen k) then begin
      Hashtbl.add seen k ();
      Hashtbl.add path k ();
      if not (holes_once m) then twice := true;
      let next m' = (m', fingerprint parts m') in
      let every () = List.map next (enabled mode l m) in
      let steps =
        if not !reduce || fault l m <> None then every ()
        else match local_step mode l m with
          | Some m' -> let (_, (k', _)) as n = next m' in if Hashtbl.mem path k' then every () else [ n ]
          | None -> every () in
      (match steps with
       | [] -> let e = ending_of [ 0; 1 ] m in if not (List.mem e !ends) then ends := e :: !ends
       | _ -> List.iter (fun (m', f) -> go m' f (depth + 1)) steps);
      Hashtbl.remove path k
    end in
  go m0 (fingerprint no_parts m0) 0;
  (!ends, !twice, Hashtbl.length seen)

(* ------------------------------------------------------------ checking *)

(* Systems whose primitive and derived endings differ: in a verdict or
   the facts, or only in the log. *)
let differ_verdict = ref 0 and differ_log = ref 0
let checked = ref 0 and cut = ref 0 and coded = ref 0 and states = ref 0 and failures = ref []
let fail_with sys why = if List.length !failures < 5 then failures := (why, sys) :: !failures

let show_sys (sys : system) = String.concat "; " (List.map (fun (k, w) ->
    Printf.sprintf "%s := %s" (if k >= 10 then Printf.sprintf "block%d" (k - 10) else Printf.sprintf "q%d" k) (show w)) sys)

let check_system ?(verbose = false) (sys : system) =
  by_codes := false;
  match explore Primitive sys, explore Derived sys with
  | exception Cut -> incr cut
  | (pe, ptwice, pn), (de, dtwice, dn) ->
      states := !states + pn + dn;
      if !by_codes then incr coded else begin
        incr checked;
        (* every order: one verdict and one set of facts, but where a fault
           follows the order; which conflict the log holds first may follow
           it too (Machine.v) *)
        let clean l = List.sort_uniq compare (List.filter_map (fun e -> if e.fault then None else Some (e.verdicts, e.owned)) l) in
        if verbose then begin
          List.iter (fun e -> Printf.printf "  P: %s\n" (show_ending e)) pe;
          List.iter (fun e -> Printf.printf "  D: %s\n" (show_ending e)) de;
          Printf.printf "  (%d and %d states)\n" pn dn
        end;
        if ptwice || dtwice then fail_with sys "a hole made twice";
        if List.length (clean pe) > 1 then fail_with sys "the primitive ends in two ways";
        if List.length (clean de) > 1 then fail_with sys "the derived form ends in two ways";
        let decided l = List.sort_uniq compare (List.map (fun e -> (e.verdicts, e.owned, e.fault)) l) in
        if decided pe <> decided de then incr differ_verdict
        else if List.sort compare pe <> List.sort compare de then incr differ_log;
        if List.sort compare pe <> List.sort compare de then
          fail_with sys (Printf.sprintf "P: %s / D: %s" (String.concat " | " (List.map show_ending pe)) (String.concat " | " (List.map show_ending de)))
      end

let ok v = PRet (Some v)
let named : (string * system) list = [
  "Asks: two questions in flight, the first reads what the second tells",
  [ (block_kind 0, PAsk (QRuled 60, PTell (Own (0, 1), Var 0, ok 0), PRet None));
    (6, PAsk (QAtLeast (Own (0, 0), Lit 1), ok 1, PRet None)); (7, PTell (Own (0, 0), Lit 1, ok 2)); (block_kind 1, ok 0) ];
  "Asks: the question in flight conflicts",
  [ (block_kind 0, PAsk (QRuled 60, PTell (Own (0, 1), Var 0, ok 0), PRet None));
    (6, PTell (Own (0, 0), Lit 1, ok 1)); (7, PAsk (QHole, PTell (Cell 0, Lit 1, PTell (Cell 0, Lit 2, ok 0)), PRet None)); (block_kind 1, ok 0) ];
  "Asks: the second question refused, the asker told so",
  [ (block_kind 0, PAsk (QRuled 60, PTell (Own (0, 1), Lit 1, ok 0), PTell (Own (0, 1), Var 0, ok 1)));
    (6, ok 1); (7, PRefuse 2); (block_kind 1, ok 0) ];
  "Asks: one question twice, each making a hole and telling it",
  [ (block_kind 0, PAsk (QRuled 61, PTell (Own (0, 0), Lit 1, ok 0), PRet None));
    (6, PAsk (QHole, PTell (Cell 0, Lit 1, PAsk (QFinal (Cell 0), ok 1, PRet None)), PRet None)); (block_kind 1, ok 0) ];
  "Asks: a round beside a question that tells what it reads",
  [ (block_kind 0, PAsk (QRuled 62, PTell (Own (0, 0), Var 1, ok 0), PRet None));
    (7, PTell (Own (0, 1), Lit 1, ok 1)); (2, PAsk (QAtLeast (Own (0, 1), Lit 1), ok 1, PRet None)); (block_kind 1, ok 0) ];
  "Asks: a question of a later stage",
  [ (block_kind 0, PAsk (QRuled 63, ok 0, PTell (Own (0, 0), Var 0, ok 1))); (6, ok 1); (block_kind 1, ok 0) ];
  "Asks: inside an attempt that a check beside it fails",
  [ (block_kind 0, PCheck (0, Lit 0, PAttempt (PAsk (QRuled 60, ok 1, ok 2), PTell (Own (0, 0), Var 0, ok 0), ok 3)));
    (0, PAsk (QHole, PTell (Cell 0, Lit 1, PTell (Cell 0, Lit 2, ok 0)), PRet None));
    (6, PAsk (QAtLeast (Own (0, 1), Lit 1), ok 1, PRet None)); (7, PTell (Own (0, 1), Lit 1, ok 1)); (block_kind 1, ok 0) ];
]

let wide = { blocks = 2; owned = 2; values = 3; kinds = [ 0; 1; 2 ]; cells = true; wide = true }
let rec product = function [] -> [ [] ] | (k, ws) :: rest -> let tails = product rest in List.concat (List.rev_map (fun w -> List.rev_map (fun s -> (k, w) :: s) tails) ws)
let sweeps = [
  (* the block asks at once in every program of three nodes; the two
     questions each of two *)
  "blocks", (fun () -> [ (block_kind 0, List.filter (fun p -> let rec has = function
                             | PAsk (QRuled k, a, b) -> k >= 60 || has a || has b
                             | PAsk (_, a, b) | PAttempt (a, _, b) | PPut (_, a, b) | PDefine (_, a, b) | PSame (_, _, a, b) -> has a || has b
                             | PDefineOr (_, a, b, c) -> has a || has b || has c
                             | PTell (_, _, c) | PCheck (_, _, c) | PCheckIn (_, _, c) | PCheckAt (_, _, _, c) -> has c
                             | PRet _ | PRefuse _ | PGive _ | PRefuseOf _ -> false in has p) (up_to { wide with kinds = [ 60; 61; 62; 63 ] } 3));
                         (6, up_to { wide with kinds = [ 0 ] } 2); (7, [ PTell (Own (0, 0), Lit 1, ok 1); PAsk (QAtLeast (Own (0, 1), Lit 1), ok 1, PRet None) ]);
                         (2, [ ok 1 ]) ]);
  (* two questions asked at once: the first every program of up to three
     nodes over asks of each other, holes, attempts, later stages and
     rounds; the second one of a few *)
  "rules", (fun () -> [ (block_kind 0, [ PAsk (QRuled 60, PTell (Own (0, 0), Var 1, PTell (Own (0, 1), Var 0, ok 0)), PRet None) ]);
                        (6, up_to { wide with kinds = [ 0; 1; 7 ] } 3);
                        (7, [ PTell (Own (0, 0), Lit 1, ok 1); PAsk (QAtLeast (Own (0, 1), Lit 1), ok 1, PRet None);
                              PAsk (QHole, PTell (Cell 0, Lit 1, ok 2), PRet None); PAsk (QRuled 6, PTell (Own (0, 1), Var 0, ok 1), PRet None);
                              PRefuse 2; PAttempt (PTell (Own (0, 0), Lit 2, ok 0), ok 1, ok 3) ]) ]);
  (* one question twice, a round beside a question, and asks inside an
     attempt; the question every fourth program of up to three nodes *)
  "twice", (fun () -> [ (block_kind 0, [ PAsk (QRuled 61, PTell (Own (0, 0), Var 1, ok 0), PRet None);
                                          PAsk (QRuled 62, PTell (Own (0, 0), Var 1, ok 0), PRet None);
                                          PAttempt (PAsk (QRuled 61, ok 1, ok 2), PTell (Own (0, 1), Var 0, ok 0), ok 3) ]);
                        (6, List.filteri (fun i _ -> i mod 4 = 0) (up_to { wide with kinds = [ 0; 2 ] } 3)); (7, [ PTell (Own (0, 1), Lit 1, ok 1) ]);
                        (2, [ ok 1; PAsk (QAtLeast (Own (0, 0), Lit 1), ok 1, PRet None) ]) ]);
]

let report name =
  Printf.printf "%s: %d systems compared in every order, %d left out (joins by codes), %d cut at %d states, %d states\n"
    name !checked !coded !cut !cap !states;
  if !differ_verdict + !differ_log > 0 then
    Printf.printf "  the two differ in %d systems: %d in a verdict or the facts, %d only in the log\n"
      (!differ_verdict + !differ_log) !differ_verdict !differ_log;
  if !failures = [] then Printf.printf "  nothing failed\n"
  else List.iter (fun (why, sys) -> Printf.printf "  FAILED %s\n    %s\n" why (show_sys sys)) (List.rev !failures)

let () =
  match Array.to_list Sys.argv with
  | [ _; "named" ] ->
      List.iter (fun (name, sys) -> Printf.printf "%s\n" name; check_system ~verbose:true sys) named;
      report "named"
  | [ _; name ] ->
      let roles = (List.assoc name sweeps) () in
      Printf.printf "%s: %s\n%!" name (String.concat ", " (List.map (fun (k, ws) -> Printf.sprintf "%d: %d" k (List.length ws)) roles));
      List.iter check_system (product roles);
      report name
  | [ _; name; "count" ] -> Printf.printf "%d systems\n" (List.length (product ((List.assoc name sweeps) ())))
  | _ -> prerr_endline "./asks named | ./asks SWEEP [count]"
