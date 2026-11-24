(* Programs of the search, as data: what is enumerated and printed. A
   program is turned into the design's `prog` by [prog], with the results
   of its asks so far in an environment. *)
open Engine

(* A value: a literal, or the result of an ask so far (0 the latest). *)
type value = Lit of int | Var of int | Term of int * value list   (* a head over arguments *)
  | Part of int * int   (* argument j of the term whose code result i holds, as `Coded` reads a cell; 0 where it has none *)
  | Arg of int * int    (* argument j of the term result i is; 0 where it is none *)
(* A fact: owned by a block (its index) with a number, or a cell held
   (a result of an ask, a cell's name). *)
type fact_e = Own of int * int | Cell of int | Coded of int   (* Coded: a cell read from a scope's value *)
  | Named of value                      (* the cell a value is *)

type question_e =
  | QFinal of fact_e
  | QAtLeast of fact_e * value
  | QHole
  | QName
  | QRuled of int
  | QDepth                              (* how many variables are open *)
  | QForce                              (* the context in force in slot 0 *)
  | QValue                              (* the value of slot 0 of the scope, as its code *)
  | QRuledIn of int                     (* a question asked on the view of slot 0 *)
  | QRuledAt of int * int               (* a question asked on the view of the variable at a level *)
  | QAnyFilled of value list            (* whether any of the holes is filled (Machine.v, `AnyFilled`) *)
  | QSettled of value                   (* the value a hole is settled at (Machine.v, `Settled`) *)
  | QAsItIs of value                    (* what a hole leads to now, or that it is open (Machine.v, `AsItIs`) *)
  | QEach of value                      (* every value of a hole's class, each taken up as it joins (Machine.v, `Each`) *)
  | QMade of int * value list           (* the hole description [k] of the values names (Machine.v, `Makes`) *)
  | QDecide of value * value            (* a hole its maker decides bound to a value by its rule (Machine.v, `Decides`) *)

(* A put: a variable opened, or a context in force. *)
type put_e = PBind | PContext

type p =
  | PRet of int option                  (* Ok v, or a refusal (None) *)
  | PAsk of question_e * p * p          (* on Ok x (x pushed), on a refusal *)
  | PTell of fact_e * value * p
  | PCheck of int * value * p           (* the question kind, the answer told *)
  | PAttempt of p * p * p               (* the body; then on Ok x (pushed), on a refusal d (pushed) *)
  | PRefuse of int                      (* a refusal that carries d *)
  | PPut of put_e * p * p               (* the body under the put; then its answer or refusal (pushed) *)
  | PDefine of value * p * p            (* the body with a value in slot 0 of its scope *)
  | PCheckIn of int * value * p         (* a check on the view of slot 0 *)
  | PGive of value                      (* Ok of a value *)
  | PRefuseOf of value                  (* a refusal that carries a value *)
  | PSame of value * value * p * p      (* where two values are one, else *)
  | PCheckAt of int * int * value * p   (* a check on the view of the variable at a level *)
  | PDefineOr of value * p * p * p      (* the body with a value in slot 0; then on Ok x, on a refusal d *)

(* The key of a block's question: blocks are questions [block_kind i]
   asked with no variable. *)
let block_kind i = 10 + i
let is_block k = k >= 10 && k < 20
let block_key i = key_of (block_kind i) []

(* How the machine reads a question's code (Machine.v, `role`): 60 to 69
   are actions, posted once in a group and the groups inside it, and so is
   every code of a later stage, as only an action has one (1, 4, 30 and
   50 to 59, `declare` in wide.ml); 70 reads whether any of the holes it
   names is filled; 71 the value a hole is settled at; 72 what a hole
   leads to now, or that it is open; 73 every value of a hole's class; 74
   to 77 make the hole a description names, the code and the values it
   is asked on, 77 a hole its maker decides; 78 binds such a hole to a
   value, its rule's. *)
let any_filled = 70
let settled = 71
let as_it_is = 72
let each = 73
let made = 74
let decides = 78
let role_of k =
  if (k >= 50 && k < 70) || k = 1 || k = 4 || k = 30 then Action
  else if k = any_filled then AnyFilled else if k = settled then Settled
  else if k = as_it_is then AsItIs else if k = each then Each
  else if k >= made && k < made + 4 then Makes else if k = decides then Decides else Question

let rec value env = function
  | Lit n -> n | Var i -> (try List.nth env i with _ -> 0)
  | Term (h, args) -> Codes.make h (List.map (value env) args)
  | Part (i, j) -> (match Codes.parts ((try List.nth env i with _ -> 0) - 1) with
      | Some (_, a) -> (try List.nth a j with _ -> 0) | None -> 0)
  | Arg (i, j) -> (match Codes.parts (try List.nth env i with _ -> 0) with
      | Some (_, a) -> (try List.nth a j with _ -> 0) | None -> 0)
(* A value as the holes' store reads it: a term, a hole, or an atom. *)
let shape_of v =
  if v >= Codes.term_base then (match Codes.parts v with Some (h, a) -> Rigid (h, a) | None -> Rigid (v, []))
  else if Engine.is_hole v then Refers v else Rigid (v, [])
(* The rule that takes an equation of two values apart (Machine.v,
   `equate`), as the checker's conversion does: a hole on either side is
   told the other side, two values alike are passed, two heads apart
   refuse, and two values with one head are taken apart argument by
   argument. Two values of the head [through] are taken apart through a
   hole the rule makes, as a prune makes one: every argument of either
   is told that hole, which the rule describes by the two values, so a
   run of the same pair, anywhere in the block, makes the same hole. It
   reads no hole: what a hole holds the engine meets when the hole is
   told. *)
let through = 6
(* The head [next] computes: [next(n)] is [n + 1], so two values of it
   that are not one term may be one number, as the language's conversion
   takes two terms that compute to one value as one. *)
let next = 5
let rec number v =
  if v < Codes.offset then Some v
  else match shape_of v with
    | Rigid (h, [ x ]) when h = next -> Option.map (fun n -> n + 1) (number x)
    | _ -> None
(* Whether a hole told a value of a rigid head is first told that head
   over parts named by (the hole, the head, the place), as the engine's
   join would tell it (design.md, C.13, the imitation in the join): off
   but where a run of the search asks it. The heads it imitates are the
   rigid ones the programs write, List (7) and Pair (8). *)
let imitating = ref false
let imitated h = !imitating && (h = 7 || h = 8)
(* The hole [a] told [b]: where [b] has a rigid head with arguments, [a]
   is told that head over its named parts first, then [b], which the
   equation of the two takes apart into the parts. *)
let told_hole a b k =
  match if Engine.is_hole b then None else (match Codes.parts b with Some (h, args) -> Some (h, args) | None -> None) with
  | Some (h, args) when imitated h && args <> [] ->
      let n = List.length args in
      let rec parts i acc =
        if i = n then Tell (Made a, Codes.make h (List.rev acc), Tell (Made a, b, k))
        else Ask (Ruled (made, [ a; h; i ]), fun r -> match r with
            | Ok p -> parts (i + 1) (p :: acc)
            | Refused _ -> Ret (Refused 1)) in
      parts 0 []
  | _ -> Tell (Made a, b, k)
(* A run's value as text, as the corpus writes it, but a hole, written
   `?`: the run of an action, by its question, the view it is asked on and
   the answer its check requires; or the equation of two values, the two
   in the order of their text. A language that orders holes by what they
   stand for reads them so; the search's language says nothing of a hole,
   so every hole reads alike. *)
let rec value_text v =
  if v >= Codes.term_base then
    (match Codes.parts v with
     | Some (h, args) -> Printf.sprintf "(term %d%s)" h (String.concat "" (List.map (fun a -> " " ^ value_text a) args))
     | None -> "?")
  else if v >= Codes.offset then
    (match described_of v with
     | Some (q, us) -> Printf.sprintf "(made %d%s)" q (String.concat "" (List.map (fun u -> " " ^ value_text u) us))
     | None -> "?")
  else string_of_int v
(* A hole Machine.v's `described` names: its code and the values it was
   asked on; the block is left out, as a value is read in its block. *)
and described_of v =
  let rec path n = if n = 0 then Some [] else match Codes.of_nat (n - 1) with
    | (x, rest) -> Option.map (fun xs -> x :: xs) (path rest) in
  match Codes.of_nat v with
  | (1, p) when p > 0 ->
      (match Codes.of_nat (p - 1) with
       | (r, 0) -> (match Codes.of_nat r with
           | (4, x) when x >= Codes.offset ->
               let (_, y) = Codes.of_nat x in
               if y < Codes.offset then None
               else let (q, us) = Codes.of_nat y in
                 if q >= made && q < made + 4 then Option.map (fun us -> (q - made, us)) (path us) else None
           | _ -> None)
       | _ -> None)
  | _ -> None
(* Whether two values of a class meet only through its imitation: with
   the join on, a pair of which neither is an imitation (a rigid head over
   parts named by a hole and that head) is passed at once, as each meets
   the imitation in an equation of its own (design.md, C.13). *)
let through_imitation = ref false
let equations_run = ref 0
let is_imitation v =
  match Codes.parts v with
  | Some (h, (_ :: _ as args)) -> List.for_all (fun p -> Engine.is_hole p && (match described_of p with
      | Some (0, [ _; h'; _ ]) -> h' = h | _ -> false)) args
  | _ -> false
let equate a b =
  if !through_imitation && !imitating && not (is_imitation a) && not (is_imitation b)
     && (match Codes.parts a, Codes.parts b with Some (h, _), Some (k, _) -> h = k && imitated h | _ -> false)
  then Ret (Ok 0) else begin
  incr equations_run;
  let rec go = function
    | [] -> Ret (Ok 0)
    | (a, b) :: rest when a = b -> go rest
    | (a, b) :: rest when number a <> None && number b <> None ->
        if number a = number b then go rest else Ret (Refused 1)
    | (a, b) :: rest when Engine.is_hole a -> told_hole a b (go rest)
    | (a, b) :: rest when Engine.is_hole b -> told_hole b a (go rest)
    | (a, b) :: rest -> (match shape_of a, shape_of b with
        | Rigid (h, xs), Rigid (k, ys) when h = through && k = through && List.length xs = List.length ys ->
            Ask (Ruled (made, [ a; b ]), fun r -> match r with
                | Ok n -> go (List.map (fun x -> (x, n)) (xs @ ys) @ rest)
                | Refused _ -> Ret (Refused 1))
        | Rigid (h, xs), Rigid (k, ys) when h = k && List.length xs = List.length ys -> go (List.combine xs ys @ rest)
        | _ -> Ret (Refused 1)) in
  go [ (a, b) ] end
(* A value as text, written as the corpus writes it (wide.ml, `tree`):
   the language's order on values is the order of their texts, which
   holds what they are and not when they were made. *)
let rec content v =
  let code v = Hashtbl.find_opt Codes.back v in
  if v >= Codes.term_base then
    match Codes.parts v with
    | Some (h, args) -> Printf.sprintf "(term %d%s)" h (String.concat "" (List.map (fun a -> " " ^ content a) args))
    | None -> (match List.find_opt (fun k -> Codes.parts (v - k) <> None) (List.init 15 (fun k -> k + 1)) with
        | Some k -> List.fold_left (fun t _ -> Printf.sprintf "(s %s)" t) (content (v - k)) (List.init k Fun.id)
        | None -> Printf.sprintf "(raw %d)" v)
  else if v < Codes.offset then string_of_int v
  else match code v with
    (* a code is made after its parts; one that is not came from a value
       that met a code by chance *)
    | Some (a, b) when a >= v || b >= v -> Printf.sprintf "(raw %d)" v
    (* the run of an equation (Machine.v `act_run`): its two values in the
       order of their text, as the machine orders them by codes the table
       gave out *)
    | Some (1, b) when code b <> None ->
        let x, y = match code b with Some (x, y) -> content x, content y | None -> assert false in
        Printf.sprintf "(p 1 (p %s %s))" (min x y) (max x y)
    | Some (a, b) -> Printf.sprintf "(p %s %s)" (content a) (content b)
    | None -> (match List.find_opt (fun k -> code (v - k) <> None) (List.init 15 (fun k -> k + 1)) with
        | Some k -> List.fold_left (fun t _ -> Printf.sprintf "(s %s)" t) (content (v - k)) (List.init k Fun.id)
        | None -> Printf.sprintf "(raw %d)" v)
let before a b = String.compare (content a) (content b) < 0
(* Whether its maker decides the hole: one made by the description code
   77, whose rule alone tells it (Machine.v, `decided`). *)
let decided v = match described_of v with Some (k, _) -> k = 3 | None -> false
let option_text c = if c = 0 then "0" else if c - 1 < Codes.offset then string_of_int c else "(s " ^ value_text (c - 1) ^ ")"
let rec path_text item n =
  if n = 0 then "0" else let (q, rest) = Codes.of_nat (n - 1) in Printf.sprintf "(s (p %s %s))" (item q) (path_text item rest)
let binding_text b =
  let (kind, known) = Codes.of_nat b in let (value, known) = Codes.of_nat known in
  Printf.sprintf "(p %s (p %s %s))" (value_text kind) (option_text value) (option_text known)
let run_text r =
  match Codes.of_nat r with
  | (0, x) -> let (key, answer) = Codes.of_nat x in let (q, view) = Codes.of_nat key in
      Printf.sprintf "(p 0 (p (p %d %s) %s))" q (path_text binding_text view) (value_text answer)
  (* a read of every value of a hole's class taken up at a value: the
     read, named by its place, then the value *)
  | (2, x) -> let (h, v) = Codes.of_nat x in Printf.sprintf "(p 2 (p %s %s))" (value_text h) (value_text v)
  | (_, x) -> let (a, b) = Codes.of_nat x in let a = value_text a and b = value_text b in
      Printf.sprintf "(p 1 (p %s %s))" (min a b) (max a b)
(* The place of the run of an action or an equation (Machine.v, `run_at`):
   its text, a step for each character, then, innermost, the run's code,
   which tells apart two runs whose texts differ only in their holes. A
   run's text is a pair's, its parentheses closed, so none starts
   another's. Its steps are [run_step] and above, where no step of the
   text reaches, so the place is apart from the text's. *)
let run_step = 256
let run_at r = let c = run_text r in r :: List.rev (List.init (String.length c) (fun i -> run_step + Char.code c.[i]))

(* The cells a value mentions: a cell's name, or those of a term's
   arguments. *)
let rec cells_of v =
  if v >= Codes.term_base then (match Codes.parts v with Some (_, a) -> List.concat_map cells_of a | None -> [])
  else if v >= Codes.offset then [ v ] else []
let fact env = function
  | Own (b, n) -> Owned (block_key b, n)
  | Cell i -> Made (try List.nth env i with _ -> 0)
  | Coded i -> Made ((try List.nth env i with _ -> 0) - 1)
  | Named v -> Made (value env v)

let question env = function
  | QFinal f -> Final (fact env f)
  | QAtLeast (f, v) -> AtLeast (fact env f, value env v)
  | QHole -> NewCell Hole
  | QName -> NewCell Name
  | QRuled k -> Ruled (k, [])
  | QDepth -> Depth
  | QForce -> InForce 0
  | QValue -> ValueAt 0
  | QRuledIn k -> Ruled (k, [0])
  | QRuledAt (k, l) -> Ruled (k, [l])
  | QAnyFilled xs -> Ruled (any_filled, List.map (value env) xs)
  | QSettled x -> Ruled (settled, [ value env x ])
  | QAsItIs x -> Ruled (as_it_is, [ value env x ])
  | QEach x -> Ruled (each, [ value env x ])
  | QMade (k, xs) -> Ruled (made + k, List.map (value env) xs)
  | QDecide (x, v) -> Ruled (decides, [ value env x; value env v ])

let rec prog env = function
  | PRet (Some v) -> Ret (Ok v)
  | PRet None -> Ret (Refused 0)
  | PAsk (q, ok, no) ->
      Ask (question env q, fun r -> match r with Ok x -> prog (x :: env) ok | Refused d -> prog (d :: env) no)
  | PTell (f, v, k) -> Tell (fact env f, value env v, prog env k)
  | PCheck (q, v, k) -> Check (q, [], value env v, prog env k)
  | PAttempt (b, ok, no) ->
      Attempt (prog env b, fun r -> match r with Ok x -> prog (x :: env) ok | Refused d -> prog (d :: env) no)
  | PRefuse d -> Ret (Refused d)
  | PDefine (v, body, k) ->
      Put (Define (0, value env v), prog env body, fun r -> prog ((match r with Ok x -> x | Refused d -> d) :: env) k)
  | PCheckIn (q, v, k) -> Check (q, [0], value env v, prog env k)
  | PGive v -> Ret (Ok (value env v))
  | PRefuseOf v -> Ret (Refused (value env v))
  | PSame (a, b, yes, no) -> if value env a = value env b then prog env yes else prog env no
  | PCheckAt (q, l, v, k) -> Check (q, [l], value env v, prog env k)
  | PDefineOr (v, body, ok, no) ->
      Put (Define (0, value env v), prog env body, fun r -> match r with Ok x -> prog (x :: env) ok | Refused d -> prog (d :: env) no)
  | PPut (pe, body, k) ->
      Put ((match pe with PBind -> Bind 0 | PContext -> Context (0, Some 1)), prog env body,
           fun r -> prog ((match r with Ok x -> x | Refused d -> d) :: env) k)

let rec size = function
  | PRet _ | PRefuse _ | PGive _ | PRefuseOf _ -> 1
  | PAsk (_, a, b) | PAttempt (_ , a, b) | PPut (_, a, b) | PDefine (_, a, b) | PSame (_, _, a, b) -> 1 + size a + size b
  | PTell (_, _, k) | PCheck (_, _, k) | PCheckIn (_, _, k) | PCheckAt (_, _, _, k) -> 1 + size k
  | PDefineOr (_, b, ok, no) -> 1 + size b + size ok + size no

(* ------------------------------------------------------------ printing *)

let rec pv = function
  | Lit n -> string_of_int n | Var i -> "x" ^ string_of_int i
  | Term (h, args) -> Printf.sprintf "t%d(%s)" h (String.concat "," (List.map pv args))
  | Part (i, j) -> Printf.sprintf "x%d.%d" i j
  | Arg (i, j) -> Printf.sprintf "x%d[%d]" i j
let pf = function Own (b, n) -> Printf.sprintf "own%d.%d" b n | Cell i -> "cell x" ^ string_of_int i | Coded i -> "cell (x" ^ string_of_int i ^ " - 1)"
  | Named v -> "cell " ^ pv v
let pq = function
  | QFinal f -> "Final " ^ pf f
  | QAtLeast (f, v) -> Printf.sprintf "AtLeast %s %s" (pf f) (pv v)
  | QHole -> "NewCell Hole" | QName -> "NewCell Name"
  | QRuled k -> "q" ^ string_of_int k
  | QDepth -> "Depth" | QForce -> "InForce 0" | QValue -> "ValueAt 0" | QRuledIn k -> Printf.sprintf "q%d [slot 0]" k
  | QRuledAt (k, l) -> Printf.sprintf "q%d [slot %d]" k l
  | QAnyFilled xs -> Printf.sprintf "AnyFilled [%s]" (String.concat ", " (List.map pv xs))
  | QSettled x -> "Settled " ^ pv x
  | QAsItIs x -> "AsItIs " ^ pv x
  | QEach x -> "Each " ^ pv x
  | QMade (k, xs) -> Printf.sprintf "Made %d [%s]" k (String.concat ", " (List.map pv xs))
  | QDecide (x, v) -> Printf.sprintf "Decide %s %s" (pv x) (pv v)
let rec show = function
  | PRet (Some v) -> Printf.sprintf "Ok %d" v
  | PRet None -> "Refused"
  | PAsk (q, a, b) -> Printf.sprintf "ask %s (ok -> %s | no -> %s)" (pq q) (show a) (show b)
  | PTell (f, v, k) -> Printf.sprintf "tell %s %s; %s" (pf f) (pv v) (show k)
  | PCheck (q, v, k) -> Printf.sprintf "check q%d %s; %s" q (pv v) (show k)
  | PAttempt (b, a, c) -> Printf.sprintf "attempt {%s} (ok -> %s | no -> %s)" (show b) (show a) (show c)
  | PRefuse d -> Printf.sprintf "Refused %d" d
  | PDefine (v, b, k) -> Printf.sprintf "define %s {%s}; %s" (pv v) (show b) (show k)
  | PCheckIn (q, v, k) -> Printf.sprintf "check q%d [slot 0] %s; %s" q (pv v) (show k)
  | PGive v -> "Ok " ^ pv v
  | PRefuseOf v -> "Refused " ^ pv v
  | PSame (a, b, y, n) -> Printf.sprintf "if %s = %s {%s} else {%s}" (pv a) (pv b) (show y) (show n)
  | PCheckAt (q, l, v, k) -> Printf.sprintf "check q%d [slot %d] %s; %s" q l (pv v) (show k)
  | PDefineOr (v, b, a, c) -> Printf.sprintf "define %s {%s} (ok -> %s | no -> %s)" (pv v) (show b) (show a) (show c)
  | PPut (pe, b, k) -> Printf.sprintf "put %s {%s}; %s" (match pe with PBind -> "Bind" | PContext -> "Context") (show b) (show k)

(* ------------------------------------------------------------ enumeration *)

(* Every program of exactly [n] nodes, with [depth] results in scope, over
   the alphabet given. *)
type alphabet = { blocks : int; owned : int; values : int; kinds : int list; cells : bool; wide : bool }

let values a depth = List.init a.values (fun n -> Lit n) @ List.init depth (fun i -> Var i)
let facts a depth =
  List.concat (List.init a.blocks (fun b -> List.init a.owned (fun n -> Own (b, n))))
  @ (if a.cells then List.init depth (fun i -> Cell i) else [])
let questions a depth =
  List.map (fun f -> QFinal f) (facts a depth)
  @ List.concat_map (fun f -> List.map (fun v -> QAtLeast (f, v)) (List.init a.values (fun n -> Lit n))) (facts a depth)
  @ (if a.cells then [QHole] else [])
  @ List.map (fun k -> QRuled k) a.kinds
  @ (if a.wide then [QDepth; QForce] else [])

let rec programs a depth n : p list =
  if n <= 0 then []
  else if n = 1 then PRet None :: List.init a.values (fun v -> PRet (Some v)) @ (if a.wide then [PRefuse 1] else [])
  else
    let splits m = List.init (m + 1) (fun i -> (i, m - i)) |> List.filter (fun (i, j) -> i >= 1 && j >= 1) in
    let two q = List.concat_map (fun (i, j) ->
        List.concat_map (fun ok -> List.map (fun no -> q ok no) (programs a (depth + 1) j)) (programs a (depth + 1) i)) (splits (n - 1)) in
    List.concat_map (fun q -> two (fun ok no -> PAsk (q, ok, no))) (questions a depth)
    @ List.concat_map (fun f -> List.concat_map (fun v -> List.map (fun k -> PTell (f, v, k)) (programs a depth (n - 1))) (values a depth)) (facts a depth)
    @ List.concat_map (fun q -> List.concat_map (fun v -> List.map (fun k -> PCheck (q, v, k)) (programs a depth (n - 1))) (values a depth)) a.kinds
    @ List.concat_map (fun m ->
        List.concat_map (fun body -> two' a depth (n - 1 - m) (fun ok no -> PAttempt (body, ok, no))) (programs a depth m))
        (List.init (n - 2) (fun m -> m + 1))
    @ (if a.wide then
         List.concat_map (fun m -> List.concat_map (fun body ->
             List.concat_map (fun pe -> List.map (fun k -> PPut (pe, body, k)) (programs a (depth + 1) (n - 1 - m))) [PBind; PContext])
             (programs a depth m)) (List.init (max 0 (n - 2)) (fun m -> m + 1))
       else [])
and two' a depth m q =
  let splits = List.init (m + 1) (fun i -> (i, m - i)) |> List.filter (fun (i, j) -> i >= 1 && j >= 1) in
  List.concat_map (fun (i, j) ->
      List.concat_map (fun ok -> List.map (fun no -> q ok no) (programs a (depth + 1) j)) (programs a (depth + 1) i)) splits

let up_to a n = List.concat (List.init n (fun i -> programs a 0 (i + 1)))

(* Whether a trial the rule of question [q] opens holds to the end of its
   frame (Machine.v, `to_end`): 52 and 53, the candidates of a hypothesis
   tried in order. *)
let to_end q = q = 52 || q = 53
