(* Programs of the search, as data: what is enumerated and printed. A
   program is turned into the design's `prog` by [prog], with the results
   of its asks so far in an environment. *)
open Engine

(* A value: a literal, or the result of an ask so far (0 the latest). *)
type value = Lit of int | Var of int
(* A fact: owned by a block (its index) with a number, or a cell held
   (a result of an ask, a cell's name). *)
type fact_e = Own of int * int | Cell of int

type question_e =
  | QFinal of fact_e
  | QAtLeast of fact_e * value
  | QHole
  | QName
  | QRuled of int

type p =
  | PRet of int option                  (* Ok v, or a refusal (None) *)
  | PAsk of question_e * p * p          (* on Ok x (x pushed), on a refusal *)
  | PTell of fact_e * value * p
  | PCheck of int * value * p           (* the question kind, the answer told *)
  | PAttempt of p * p * p               (* the body; then on Ok x (pushed), on a refusal *)

(* The key of a block's question: blocks are questions [block_kind i]
   asked with no variable. *)
let block_kind i = 10 + i
let block_key i = key_of (block_kind i) []

let value env = function Lit n -> n | Var i -> (try List.nth env i with _ -> 0)
let fact env = function
  | Own (b, n) -> Owned (block_key b, n)
  | Cell i -> Made (try List.nth env i with _ -> 0)

let question env = function
  | QFinal f -> Final (fact env f)
  | QAtLeast (f, v) -> AtLeast (fact env f, value env v)
  | QHole -> NewCell Hole
  | QName -> NewCell Name
  | QRuled k -> Ruled (k, [])

let rec prog env = function
  | PRet (Some v) -> Ret (Ok v)
  | PRet None -> Ret (Refused 0)
  | PAsk (q, ok, no) ->
      Ask (question env q, fun r -> match r with Ok x -> prog (x :: env) ok | Refused _ -> prog env no)
  | PTell (f, v, k) -> Tell (fact env f, value env v, prog env k)
  | PCheck (q, v, k) -> Check (q, [], value env v, prog env k)
  | PAttempt (b, ok, no) ->
      Attempt (prog env b, fun r -> match r with Ok x -> prog (x :: env) ok | Refused _ -> prog env no)

let rec size = function
  | PRet _ -> 1
  | PAsk (_, a, b) | PAttempt (_ , a, b) -> 1 + size a + size b
  | PTell (_, _, k) | PCheck (_, _, k) -> 1 + size k

(* ------------------------------------------------------------ printing *)

let pv = function Lit n -> string_of_int n | Var i -> "x" ^ string_of_int i
let pf = function Own (b, n) -> Printf.sprintf "own%d.%d" b n | Cell i -> "cell x" ^ string_of_int i
let pq = function
  | QFinal f -> "Final " ^ pf f
  | QAtLeast (f, v) -> Printf.sprintf "AtLeast %s %s" (pf f) (pv v)
  | QHole -> "NewCell Hole" | QName -> "NewCell Name"
  | QRuled k -> "q" ^ string_of_int k
let rec show = function
  | PRet (Some v) -> Printf.sprintf "Ok %d" v
  | PRet None -> "Refused"
  | PAsk (q, a, b) -> Printf.sprintf "ask %s (ok -> %s | no -> %s)" (pq q) (show a) (show b)
  | PTell (f, v, k) -> Printf.sprintf "tell %s %s; %s" (pf f) (pv v) (show k)
  | PCheck (q, v, k) -> Printf.sprintf "check q%d %s; %s" q (pv v) (show k)
  | PAttempt (b, a, c) -> Printf.sprintf "attempt {%s} (ok -> %s | no -> %s)" (show b) (show a) (show c)

(* ------------------------------------------------------------ enumeration *)

(* Every program of exactly [n] nodes, with [depth] results in scope, over
   the alphabet given. *)
type alphabet = { blocks : int; owned : int; values : int; kinds : int list; cells : bool }

let values a depth = List.init a.values (fun n -> Lit n) @ List.init depth (fun i -> Var i)
let facts a depth =
  List.concat (List.init a.blocks (fun b -> List.init a.owned (fun n -> Own (b, n))))
  @ (if a.cells then List.init depth (fun i -> Cell i) else [])
let questions a depth =
  List.map (fun f -> QFinal f) (facts a depth)
  @ List.concat_map (fun f -> List.map (fun v -> QAtLeast (f, v)) (List.init a.values (fun n -> Lit n))) (facts a depth)
  @ (if a.cells then [QHole] else [])
  @ List.map (fun k -> QRuled k) a.kinds

let rec programs a depth n : p list =
  if n <= 0 then []
  else if n = 1 then PRet None :: List.init a.values (fun v -> PRet (Some v))
  else
    let splits m = List.init (m + 1) (fun i -> (i, m - i)) |> List.filter (fun (i, j) -> i >= 1 && j >= 1) in
    let two q = List.concat_map (fun (i, j) ->
        List.concat_map (fun ok -> List.map (fun no -> q ok no) (programs a depth j)) (programs a (depth + 1) i)) (splits (n - 1)) in
    List.concat_map (fun q -> two (fun ok no -> PAsk (q, ok, no))) (questions a depth)
    @ List.concat_map (fun f -> List.concat_map (fun v -> List.map (fun k -> PTell (f, v, k)) (programs a depth (n - 1))) (values a depth)) (facts a depth)
    @ List.concat_map (fun q -> List.concat_map (fun v -> List.map (fun k -> PCheck (q, v, k)) (programs a depth (n - 1))) (values a depth)) a.kinds
    @ List.concat_map (fun m ->
        List.concat_map (fun body -> two' a depth (n - 1 - m) (fun ok no -> PAttempt (body, ok, no))) (programs a depth m))
        (List.init (n - 2) (fun m -> m + 1))
and two' a depth m q =
  let splits = List.init (m + 1) (fun i -> (i, m - i)) |> List.filter (fun (i, j) -> i >= 1 && j >= 1) in
  List.concat_map (fun (i, j) ->
      List.concat_map (fun ok -> List.map (fun no -> q ok no) (programs a depth j)) (programs a (depth + 1) i)) splits

let up_to a n = List.concat (List.init n (fun i -> programs a 0 (i + 1)))
