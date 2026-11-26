(* The programs of the holes, run on Engine.v in every order.

   Engine.v is extracted to OCaml (`EngineExtract.v`) and given a small
   language: values are terms of heads over parts, holes, and three
   values no head takes apart. Each program is a block's question and the
   rules it asks and posts, read from a file of its own
   (`luminus_machine/tests/reference/programs/`, which the Rust's tests
   of the reference read too); it is run from the start in every order of
   its steps, states alike merged by a fingerprint, and checked:
   - every order ends alike: the block's verdict, or the same fault, and
     each hole Root holds settled at the same value;
   - the verdict is the one expected;
   - two steps from one state meet again within one step each, where
     neither faults (local confluence);
   - the statements of layer 1 (Checks.v), on every state, step and run
     of every program, running;
   - the statements of ../necessary/ and `alike_steps_alike`, on every
     state of the named programs, running, and the explanation's, on the
     same program run explaining (below, "the statements of
     ../necessary/").

   `./holes.sh` builds and runs every program; `./holes.sh PREFIX` those
   whose path under `programs/` starts with it (`./holes.sh decided/`); `SHOW=1` prints every ending; `EVERY=1`
   names the program of every failure of a statement; `EXPLAIN=0` leaves
   the explaining runs out; `CHECKS=0` runs no statement; `COST=1` prints
   the work of each program; `CAP` bounds
   the states of a program; `DRAWS` and `SEED` choose the random part;
   `MODEL=1` writes what the model says of each program, named and drawn,
   under the reference's `model/` (the "model's file", below). *)
open Engine

(* ------------------------------------------------------------ values *)

(* A value is a number for a term: an atom (a head with no parts; the
   small ones are numbers too), a head over parts, a hole, and ten that
   no head takes apart: [next(n)], which computes to n + 1, so the
   language's equation takes it as one with that number; [thr(...)],
   whose equation goes through a hole it makes; [loop(k)], which the
   equation takes as one with 24(loop(k)), a stream with no hole in it;
   [sel(?y)], whose head waits on ?y: Nat where ?y is Bool, next(4) where
   ?y is 5, else Bool;
   [wrap(v)], which computes to [v], so the language's equation takes it
   as one with a head over parts; [checked(k)], whose equation requires
   a question, which would open a check outside its run; and [asking(k)],
   whose equation asks a question, tells fact 5 and posts action 60, then
   takes two of one parity as one; [whole(k,?h)], whose equation reads
   ?h's head, which a barrier answers where ?h's class holds no head;
   [settled(?h)], whose equation reads ?h settled; and [rounding(k)],
   whose equation asks question 40, or 41 from 10, which asks itself. *)
type term = Atom of int | Node of int * int list | HoleT of hole | Next of int | Thr of int list | Loop of int | Sel of int | Wrap of int | Checked of int | Asking of int | Whole of int * int | Settled of int | Rounding of int
let terms : (term, int) Hashtbl.t = Hashtbl.create 1024
let back : (int, term) Hashtbl.t = Hashtbl.create 1024
let intern t = match Hashtbl.find_opt terms t with
  | Some v -> v
  | None -> let v = Hashtbl.length terms in Hashtbl.add terms t v; Hashtbl.add back v t; v
let () = for n = 0 to 99 do ignore (intern (Atom n)) done
let atom n = intern (Atom n)
let term v = Hashtbl.find back v
let nat = atom 3 and bool = atom 4
let list_ = 7 and pair = 8
let node h ps = if ps = [] then atom h else intern (Node (h, ps))
let lst x = node list_ [ x ]
let pr a b = node pair [ a; b ]
let next x = intern (Next x)
let thr xs = intern (Thr xs)
let loop k = intern (Loop k)
let checked k = intern (Checked k)
let asking k = intern (Asking k)
let whole k h = intern (Whole (k, h))
let settled_of h = intern (Settled h)
let rounding k = intern (Rounding k)
let wrap x = intern (Wrap x)
let hv x = intern (HoleT x)
let as_hole v = match term v with HoleT x -> x | _ -> failwith "not a hole"
let is_hole_v v = match term v with HoleT _ -> true | _ -> false
let sel y = match term y with Atom 4 -> nat | Atom 5 -> next (atom 4) | Atom _ | Node _ -> bool | _ -> intern (Sel y)

(* The data a language declares: a question, an action and a description
   are a code over values. *)
let data : (int * int list, int) Hashtbl.t = Hashtbl.create 256
let data_back : (int, int * int list) Hashtbl.t = Hashtbl.create 256
let datum code args = match Hashtbl.find_opt data (code, args) with
  | Some w -> w
  | None -> let w = Hashtbl.length data in Hashtbl.add data (code, args) w; Hashtbl.add data_back w (code, args); w
let undatum w = Hashtbl.find data_back w

let rec content v = match term v with
  | Atom n -> string_of_int n
  | Node (h, ps) -> Printf.sprintf "(%d%s)" h (String.concat "" (List.map (fun p -> " " ^ content p) ps))
  | HoleT x -> "?" ^ hole_text x
  | Next x -> "(next " ^ content x ^ ")"
  | Thr xs -> "(thr" ^ String.concat "" (List.map (fun p -> " " ^ content p) xs) ^ ")"
  | Loop k -> "(loop " ^ string_of_int k ^ ")"
  | Checked k -> "(checked " ^ string_of_int k ^ ")"
  | Asking k -> "(asking " ^ string_of_int k ^ ")"
  | Whole (k, h) -> "(whole " ^ string_of_int k ^ " " ^ content h ^ ")"
  | Settled h -> "(settled " ^ content h ^ ")"
  | Rounding k -> "(rounding " ^ string_of_int k ^ ")"
  | Sel y -> "(sel " ^ content y ^ ")"
  | Wrap x -> "(wrap " ^ content x ^ ")"
and datum_text w = let (c, args) = undatum w in
  Printf.sprintf "[%d%s]" c (String.concat "" (List.map (fun a -> " " ^ content a) args))
and hole_text = function
  | Described (b, Opened w) -> Printf.sprintf "%d%s" b (datum_text w)
  | Described (b, Decides w) -> Printf.sprintf "%d!%s" b (datum_text w)
  | Part (x, h, i) -> Printf.sprintf "(%s.%d.%d)" (hole_text x) h i

(* ------------------------------------------------------------ the language *)

let shape_of v = match term v with
  | Atom n -> HeadOver (n, []) | Node (h, ps) -> HeadOver (h, ps) | HoleT x -> IsHole x
  | Next _ | Thr _ | Loop _ | Wrap _ | Checked _ | Asking _ | Whole _ | Settled _ | Rounding _ -> Other | Sel _ -> Waits
let rebuild h ps = node h ps
(* A head from 1000 holds, in its last digit, what the equation reads
   beside its parts and ignores: its key leaves it out, and a hole's own
   head at a key holds none. *)
let head_key h = if h >= 1000 then h - h mod 10 else h
let own_head (_ : hole) h = head_key h
(* How deep a value goes: one more than its deepest part. *)
let rec depth v = match term v with
  | Node (_, ps) -> 1 + List.fold_left (fun m p -> max m (depth p)) 0 ps
  | _ -> 0

(* The number a value is to the equation: an atom's, and one more than
   its value for [next]. *)
let rec number v = match term v with
  | Atom n -> Some n
  | Next x -> Option.map (fun n -> n + 1) (number x)
  | _ -> None

(* The language's equation of two values the tell does not take apart:
   two numbers by their number, a hole told the other side, [sel] once
   its hole has a head, two [thr] through a hole it makes and every part
   told that hole, two [checked] once question 71 answers 0, [loop(k)]
   and 24(v) where it is one with v, two values of one head part by
   part; else refused. Two heads it refuses at once, reading nothing
   (`value_laws`): two atoms are two numbers. *)
let equation a b =
  let rec go = function
    | [] -> Ret (Ok (atom 0))
    | (a, b) :: rest when a = b -> go rest
    | (a, b) :: rest when (match term a with Wrap _ -> true | _ -> false) || (match term b with Wrap _ -> true | _ -> false) ->
        let x, o = match term a with Wrap x -> (x, b) | _ -> (match term b with Wrap x -> (x, a) | _ -> assert false) in
        go ((x, o) :: rest)
    | (a, b) :: rest when (match term a with Sel _ -> true | _ -> false) || (match term b with Sel _ -> true | _ -> false) ->
        let s, o = match term a with Sel y -> (y, b) | _ -> (match term b with Sel y -> (y, a) | _ -> assert false) in
        HeadOf (as_hole s, fun yv -> go ((sel yv, o) :: rest))
    | (a, b) :: rest when number a <> None && number b <> None ->
        if number a = number b then go rest else Ret (Refused (atom 1))
    | (a, b) :: rest when is_hole_v a -> Tell (as_hole a, b, go rest)
    | (a, b) :: rest when is_hole_v b -> Tell (as_hole b, a, go rest)
    | (a, b) :: rest -> (match term a, term b with
        | Thr xs, Thr ys when List.length xs = List.length ys ->
            MakeHole (datum 900 [ a; b ], fun n -> go (List.map (fun x -> (x, hv n)) (xs @ ys) @ rest))
        | Node (h, xs), Node (k, ys) when head_key h = head_key k && List.length xs = List.length ys -> go (List.combine xs ys @ rest)
        | Checked _, Checked _ -> Require (datum 71 [], atom 0, go rest)
        | Whole (_, h), Whole (_, _) -> HeadOf (as_hole h, fun _ -> go rest)
        | Settled h, Settled _ -> SettledValue (as_hole h, fun _ -> go rest)
        | Rounding n, Rounding _ ->
            Ask (datum (if n < 10 then 40 else 41) [], function Ok v when v = atom 1 -> go rest | _ -> Ret (Refused (atom 1)))
        | Asking n, Asking m ->
            Ask (datum 72 [], fun _ -> TellFact (5, atom 3, Post (datum 60 [], if (n + m) mod 2 = 0 then go rest else Ret (Refused (atom 1)))))
        | Loop _, Node (24, [ y ]) -> go ((a, y) :: rest)
        | Node (24, [ y ]), Loop _ -> go ((b, y) :: rest)
        | _ -> Ret (Refused (atom 1))) in
  go [ (a, b) ]

(* Codes: 10 the block; 25, 26 and 40 to 49 questions that ask
   themselves, from 0; 30, 50, 51 and 54 to 57 choices of stage 2, 52 and
   53 of stage 4, tried to the end of their frame, 58 and 59 of stage 6,
   each kind of choice a stage of its own; a choice is for the hole that
   is its first argument, and 54 to 57 and 59 stand at that hole's place; 60 to 69 actions
   that propagate; 91, 93 and 95 the stages 1, 3 and 5 a frame names
   (`known-by`), each a kind of its own between the kinds of choice; 99
   the stage after every choice, at which a frame of a run that is no
   choice's is answered; every other code a question. Two answers of a
   question
   join by the greatest, but of 70 to 79, which join only where they are
   one: a requirement of one answered otherwise is a conflict (`Unmet`). *)
let is_action c = c = 30 || (c >= 50 && c < 70)
let stage_of c = if c = 52 || c = 53 then 4 else if c = 30 || (c >= 50 && c < 58) then 2 else if c = 58 || c = 59 then 6
  else if c = 91 || c = 93 || c = 95 then c - 90 else if c = 99 then 9 else 0
let rules : (int * (int list -> prog)) list ref = ref []
let rule_of w = let (c, args) = undatum w in
  match List.assoc_opt c !rules with Some r -> r args | None -> Ret (Refused (atom 77))
let before a b = String.compare (content a) (content b) < 0
let action_before a b =
  let (c, xs) = undatum a and (d, ys) = undatum b in
  c < d || (c = d && String.compare (String.concat " " (List.map content xs)) (String.concat " " (List.map content ys)) < 0)

(* Facts. Fact [f] is block [f / 10]'s. By its last digit: 0 to 4 rise
   over the atoms 0 to 9 by the greatest, final at 9; 5 to 7 are told
   once; 8 and 9 are read whole, sets of numbers joined by the greatest,
   from 0. *)
let fact_join f a b =
  let k = f mod 10 in
  if k >= 8 then Some (max a b)
  else if k < 5 && a <= 9 && b <= 9 then Some (max a b)
  else if a = b then Some a else None
let fact_final f v = let k = f mod 10 in if k < 5 then v = atom 9 else k < 8

let language : language = {
  shape_of; depth; rebuild; head_key; own_head; of_hole = hv;
  join = fact_join;
  is_final = fact_final; whole = (fun f -> if f mod 10 >= 8 then Some (atom 0) else None); owner = (fun f -> f / 10);
  rule = rule_of;
  answer_join = (fun q a b -> let (c, _) = undatum q in
                   if c >= 70 && c < 80 then (if a = b then Some a else None) else Some (max a b));
  assumption = (fun q -> let (c, _) = undatum q in if c = 25 || c = 26 || (c >= 40 && c < 50) then Some (atom 0) else None);
  block_question = (fun b -> datum (10 + b) []);
  perform = rule_of;
  stage = (fun a -> stage_of (fst (undatum a)));
  place_of_action = (fun a -> let (c, args) = undatum a in
                      match args with
                      | x :: _ when (c >= 54 && c <= 57 || c = 59) && is_hole_v x ->
                          (match as_hole x with
                           | Described (_, Opened w) -> Some { statement = fst (undatum w); node = 0; inside = 0 }
                           | _ -> Some { statement = c; node = 0; inside = 0 })
                      | _ -> Some { statement = c; node = 0; inside = 0 });
  (* questions 80 to 89 stand at their code, as a question about a node of
     the source does; every other question at no place *)
  place_of_question = (fun q -> let c = fst (undatum q) in
                         if c >= 80 && c < 90 then Some { statement = c; node = 0; inside = 0 } else None);
  holds_to_end = (fun a -> let c = fst (undatum a) in c = 52 || c = 53);
  (* a choice is for the hole its first argument is *)
  choice_hole = (fun a -> let (c, args) = undatum a in
                  if stage_of c = 0 then None else match args with x :: _ when is_hole_v x -> Some (as_hole x) | _ -> None);
  equation; value_before = before; action_before;
}

(* ------------------------------------------------------------ the rules' words *)

(* A hole's head, as an atom; a value no head takes apart, as it is. *)
let head_value v = match term v with Node (h, _) -> atom h | _ -> v
let dv d = hv (decided_hole d)
(* A check of a question, or a post of an action or a choice. *)
let check c args k = if is_action c then Post (datum c args, k) else Require (datum c args, atom 0, k)
let checks cs args k = List.fold_right (fun c k -> check c args k) cs k

(* ------------------------------------------------------------ the programs *)

(* The programs are data, one file each, read here and by the Rust's
   tests of the reference: `../../../compiler/crates/luminus_machine/
   tests/reference/programs/<what it is about>/<name>.program`, whose
   README says the language. `holes.sh` gives the folder in REFERENCE. *)

type expect = Answers of int | Refuses | Faults | Undecided

type sexp = Word of string | Group of sexp list

(* An S-expression's words and lists, `;` to the end of a line a
   comment. *)
let read_sexps text =
  let n = String.length text in
  let i = ref 0 in
  let rec skip () =
    if !i < n then match text.[!i] with
      | ' ' | '\t' | '\n' | '\r' -> incr i; skip ()
      | ';' -> while !i < n && text.[!i] <> '\n' do incr i done; skip ()
      | _ -> () in
  let rec one () =
    skip ();
    if !i >= n then failwith "the text ends inside an expression";
    match text.[!i] with
    | '(' -> incr i; let items = many () in
        if !i >= n || text.[!i] <> ')' then failwith "a list not closed";
        incr i; Group items
    | ')' -> failwith "a `)` with no `(`"
    | _ -> let start = !i in
        while !i < n && not (String.contains " \t\n\r();" text.[!i]) do incr i done;
        Word (String.sub text start (!i - start))
  and many () =
    skip ();
    if !i < n && text.[!i] <> ')' then let x = one () in x :: many () else [] in
  let all = many () in
  if !i < n then failwith "a `)` with no `(`";
  all

let rec sexp_text = function
  | Word w -> w
  | Group xs -> "(" ^ String.concat " " (List.map sexp_text xs) ^ ")"
let bad what e = failwith (Printf.sprintf "%s: %s" what (sexp_text e))
let number_of = function
  | Word w -> (match int_of_string_opt w with Some n -> n | None -> bad "a number" (Word w))
  | e -> bad "a number" e

(* What a name of a program stands for: a value, a list, a result or a
   decided hole. *)
type bound = Value of int | Values of bound list | Result of result | Decision of decided

let value_of = function Value v -> v | _ -> failwith "not a value"
let values_of = function Values l -> List.map value_of l | _ -> failwith "not a list"

(* The values a program writes, also the marks' and the model's. *)
let rec expression env e = match e with
  | Word "Nat" -> Value nat | Word "Bool" -> Value bool
  | Word w -> (match int_of_string_opt w with
      | Some n -> Value (atom n)
      | None -> (match List.assoc_opt w env with Some b -> b | None -> failwith ("unbound name " ^ w)))
  | Group (Word f :: xs) -> (
      let v x = value_of (expression env x) and k x = number_of x in
      match f, xs with
      | "List", [ x ] -> Value (lst (v x))
      | "Pair", [ x; y ] -> Value (pr (v x) (v y))
      | "node", h :: ps -> Value (node (k h) (List.map v ps))
      | "nest", [ n; h; x ] -> Value (List.fold_left (fun w _ -> node (k h) [ w ]) (v x) (List.init (k n) Fun.id))
      | "next", [ x ] -> Value (next (v x))
      | "thr", ps -> Value (thr (List.map v ps))
      | "loop", [ n ] -> Value (loop (k n))
      | "sel", [ x ] -> Value (sel (v x))
      | "wrap", [ x ] -> Value (wrap (v x))
      | "checked", [ n ] -> Value (checked (k n))
      | "asking", [ n ] -> Value (asking (k n))
      | "whole", [ n; x ] -> Value (whole (k n) (v x))
      | "settled", [ x ] -> Value (settled_of (v x))
      | "rounding", [ n ] -> Value (rounding (k n))
      | "list", xs -> Values (List.map (expression env) xs)
      | "nth", [ l; i ] -> (match expression env l with
          | Values bs -> (match List.nth_opt bs (k i) with Some b -> b | None -> bad "an index past the list" e)
          | _ -> bad "a list" l)
      | "length", [ l ] -> (match expression env l with Values bs -> Value (atom (List.length bs)) | _ -> bad "a list" l)
      | "decided", [ d ] -> (match expression env d with Decision x -> Value (dv x) | _ -> bad "a decided hole" d)
      | _ -> bad "a value" e)
  | _ -> bad "a value" e

(* A pattern binds a name, nothing (`_`), or the items of a list, the
   atom 0 for an item the list lacks. *)
let rec bind env p b = match p with
  | Word "_" -> env
  | Word w -> (w, b) :: env
  | Group ps ->
      let items = match b with Values l -> l | _ -> failwith "a list pattern of no list" in
      List.fold_left (fun env (i, p) -> bind env p (match List.nth_opt items i with Some x -> x | None -> Value (atom 0)))
        env (List.mapi (fun i p -> (i, p)) ps)

let condition env = function
  | Group [ Word "="; a; b ] -> value_of (expression env a) = value_of (expression env b)
  | Group [ Word "hole?"; a ] -> is_hole_v (value_of (expression env a))
  | e -> bad "a condition" e

let codes = function Group cs -> List.map number_of cs | e -> bad "a list of codes" e
let names = function Group ns -> ns | e -> bad "a list of names" e

(* A program's run: each form a verb of Engine.v's `prog`, or a few
   verbs the language names once. *)
let rec run env p =
  let go x b k = run (bind env x b) k in
  let v e = value_of (expression env e) and vs e = values_of (expression env e) in
  let hole_of e = as_hole (v e) in
  let decision e = match expression env e with Decision d -> d | _ -> bad "a decided hole" e in
  match p with
  | Group [ Word "ret"; e ] -> Ret (Ok (v e))
  | Group [ Word "refuse"; e ] -> Ret (Refused (v e))
  | Group [ Word "taken-back" ] -> Ret TakenBack
  | Group [ Word "give"; r ] -> (match expression env r with Result r -> Ret r | _ -> bad "a result" r)
  | Group [ Word "tell"; x; e; k ] -> Tell (hole_of x, v e, run env k)
  | Group [ Word "head"; x; n; k ] -> HeadOf (hole_of x, fun w -> go n (Value (head_value w)) k)
  | Group [ Word "parts"; x; n; k ] ->
      HeadOf (hole_of x, fun w -> go n (Values (List.map (fun p -> Value p) (match term w with Node (_, ps) -> ps | _ -> []))) k)
  (* a settled read until the stage of the rule it is written in: its
     choice's, or the stage after every choice *)
  | Group [ Word "settled"; x; n; found; open_ ] ->
      let stage = match List.assoc_opt "%stage" env with Some (Value a) -> a | _ -> datum 99 [] in
      KnownBy (stage, SettledValue (hole_of x, fun w -> Ret (Ok w)),
               function Some (Ok w) -> go n (Value w) found | Some r -> Ret r | None -> run env open_)
  | Group [ Word "known-by"; code; body; n; found; open_ ] ->
      KnownBy (datum (number_of code) [], run env body,
               function Some (Ok w) -> go n (Value w) found | Some r -> Ret r | None -> run env open_)
  | Group [ Word "hole"; code; args; n; k ] -> MakeHole (datum (number_of code) (vs args), fun x -> go n (Value (hv x)) k)
  | Group [ Word "holes"; site; args; ns; k ] ->
      let site = number_of site and args = vs args in
      let rec make i env = function
        | [] -> run env k
        | n :: rest -> MakeHole (datum site (args @ [ atom i ]), fun x -> make (i + 1) (bind env n (Value (hv x))) rest) in
      make 0 env (names ns)
  | Group [ Word "giving"; ns; cs; k ] ->
      let ns = names ns in
      run env (Group [ Word "holes"; Word "0"; Group [ Word "list" ]; Group ns;
                       Group [ Word "checks"; Group (List.map (fun c -> Word (string_of_int c)) (codes cs)); Group (Word "list" :: ns); k ] ])
  | Group [ Word "check"; c; args; k ] -> check (number_of c) (vs args) (run env k)
  | Group [ Word "checks"; cs; args; k ] -> checks (codes cs) (vs args) (run env k)
  | Group [ Word "make-decided"; args; n; k ] -> MakeDecided (datum 103 (vs args), fun d -> go n (Decision d) k)
  | Group [ Word "decide"; d; e; k ] -> Decide (decision d, v e, run env k)
  | Group [ Word "bound"; d; n; k ] -> Bound (decision d, fun w -> go n (Value w) k)
  | Group [ Word "as-decided"; e; n; yes; no ] -> (match term (v e) with
      | HoleT (Described (b, Decides w)) -> go n (Decision (DecidedHole (b, w))) yes
      | _ -> run env no)
  | Group [ Word "attempt"; body; n; ok; m; no ] ->
      Attempt (run env body, function Ok w -> go n (Value w) ok | Refused d -> go m (Value d) no | TakenBack -> go m (Value (atom 0)) no)
  | Group [ Word "try"; body ] -> Attempt (run env body, fun r -> Ret r)
  | Group [ Word "asks"; q; args; n; k ] ->
      Ask (datum (number_of q) (vs args), function Ok w -> go n (Value w) k | Refused _ -> Ret (Refused (atom 0)) | TakenBack -> Ret TakenBack)
  | Group [ Word "ruled"; q; args; n; ok; m; other ] ->
      Ask (datum (number_of q) (vs args), function Ok w -> go n (Value w) ok | r -> go m (Result r) other)
  | Group [ Word "fact-tell"; f; e; k ] -> TellFact (number_of f, v e, run env k)
  | Group [ Word "fact-at-least"; f; e; k ] -> AtLeast (number_of f, v e, run env k)
  | Group [ Word "fact-final"; f; n; k ] -> FinalValue (number_of f, fun w -> go n (Value w) k)
  | Group [ Word "fact-whole"; f; n; k ] -> WholeValue (number_of f, fun w -> go n (Value w) k)
  | Group [ Word "if"; c; yes; no ] -> if condition env c then run env yes else run env no
  | Group [ Word "let"; x; e; k ] -> go x (expression env e) k
  | Group [ Word "case"; e; h; ps; yes; no ] -> (match term (v e) with
      | Node (head, parts) -> run (bind (bind env h (Value (atom head))) ps (Values (List.map (fun p -> Value p) parts))) yes
      | _ -> run env no)
  | e -> bad "a verb" e

(* A program read: its rules, each a code, the pattern of its arguments
   and its run, and what the engine must say of it, its mark. *)
let root_marks : (string, string list) Hashtbl.t = Hashtbl.create 16
let program_of_text name text =
  let lines = String.split_on_char '\n' text in
  let all_marks = List.filter_map (fun l ->
      let l = String.trim l in
      if String.length l > 3 && String.sub l 0 3 = ";~ " then Some (String.sub l 3 (String.length l - 3)) else None) lines in
  let is_root m = String.length m > 5 && String.sub m 0 5 = "ROOT " in
  let roots = List.map (fun m -> String.trim (String.sub m 5 (String.length m - 5))) (List.filter is_root all_marks) in
  let marks = List.filter (fun m -> not (is_root m)) all_marks in
  let description = match lines with
    | l :: _ when String.length l > 2 && String.sub l 0 2 = "; " -> String.sub l 2 (String.length l - 2)
    | _ -> "" in
  let expected = match marks with
    | [ m ] -> (match read_sexps m with
        | [ Word "ANSWER"; e ] -> Answers (value_of (expression [] e))
        | [ Word "REFUSED" ] -> Refuses
        | [ Word "FAULT" ] -> Faults
        | [ Word "UNDECIDED" ] -> Undecided
        | _ -> failwith (name ^ ": a mark is ANSWER v, REFUSED, FAULT or UNDECIDED"))
    | _ -> failwith (name ^ ": a program has one mark") in
  let rules = List.map (function
      | Group [ Word "rule"; c; pattern; body ] ->
          let c = number_of c in
          (c, fun args ->
              let stage = if stage_of c > 0 then datum c args else datum 99 [] in
              run (bind [ ("%stage", Value stage) ] pattern (Values (List.map (fun a -> Value a) args))) body)
      | e -> bad (name ^ ": a rule") e) (read_sexps text) in
  let named = if description = "" then name else name ^ ": " ^ description in
  if roots <> [] then Hashtbl.replace root_marks named roots;
  (named, rules, expected)

let read_file path = let ic = open_in_bin path in
  let s = really_input_string ic (in_channel_length ic) in close_in ic; s

(* Every program under the folder, each by its path in it, in the order of
   the paths. *)
let program_files () =
  let root = Filename.concat (try Sys.getenv "REFERENCE" with Not_found -> failwith "REFERENCE names the folder of the reference") "programs" in
  let rec walk rel =
    let dir = if rel = "" then root else Filename.concat root rel in
    List.concat_map (fun f -> let r = if rel = "" then f else Filename.concat rel f in
                      if Sys.is_directory (Filename.concat root r) then walk r
                      else if Filename.check_suffix f ".program" then [ r ] else [])
      (List.sort compare (Array.to_list (Sys.readdir dir))) in
  List.map (fun r -> (r, Filename.concat root r)) (walk "")

(* A program's place in the folder, and the program. *)
let named_programs = List.map (fun (r, path) ->
    (r, program_of_text (Filename.remove_extension r) (read_file path))) (program_files ())
let programs = named_programs

(* ------------------------------------------------------------ running *)

let ms x = Marshal.to_string x [ Marshal.Closures; Marshal.No_sharing ]
let sorted l = List.sort compare (List.map ms l)
let latest l = List.rev (List.fold_left (fun acc (k, v) -> if List.mem_assoc k acc then acc else (k, v) :: acc) [] l)
let told_key t = (t.holds, sorted t.told_by)
(* A layer's equations by their closure: its classes, each sorted, and
   its decisions. *)
let closure_key (es : equality list) =
  let pairs = List.map (fun e -> (e.one, e.other)) es in
  let values = List.sort_uniq compare (List.concat_map (fun (a, b) -> [ a; b ]) pairs) in
  let rec grow seen = let next = List.sort_uniq compare (seen @ List.concat_map (fun (a, b) ->
      if List.mem a seen then [ b ] else if List.mem b seen then [ a ] else []) pairs) in
    if next = seen then seen else grow next in
  let classes = List.sort_uniq compare (List.map (fun v -> grow [ v ]) values) in
  let norm (a, b) = if a <= b then (a, b) else (b, a) in
  (classes, List.sort_uniq compare (List.filter_map (fun e -> if e.by_rule then Some (norm (e.one, e.other)) else None) es))
let task_key t = ms (t.program, t.stack, t.asked, t.group_of, t.name, t.works_for, t.origin_of, sorted t.depends)
let group_key g =
  ms (g.gid, g.up, ms g.kind_of_group, g.opened_at,
      List.sort compare (List.map (fun (f, t) -> (f, told_key t)) (latest g.facts)),
      closure_key g.equations,
      List.sort_uniq compare g.made, List.sort_uniq compare (List.filter (function Equated _ -> false | _ -> true) g.posted), g.main, g.ends,
      List.sort_uniq compare g.frozen,
      List.sort_uniq compare (List.map (fun (Conflict (w, from), x) -> ms (w, List.sort_uniq compare (List.map ms from), x)) g.met_here),
      List.sort_uniq compare g.kept_makers,
      List.sort_uniq compare (List.map (fun (x, Conflict (w, from)) -> ms (x, w, List.sort_uniq compare (List.map ms from))) g.trials_given_up))
(* A state's fingerprint: its parts as bytes, closures with what they
   hold, lists read as multisets, a layer by its latest value of each fact
   and its equations by their closure; which pairs were met is left out,
   as no read sees it: the search merges only states `alike` takes as
   one. *)
let fingerprint s =
  Digest.string (ms (List.sort compare (List.map task_key s.tasks), List.sort compare (List.map group_key s.groups),
                     sorted s.awaiting, List.sort compare s.choices, sorted s.aside, List.sort compare s.verdicts,
                     List.sort_uniq compare (List.map (fun (Conflict (w, from)) -> ms (w, List.sort_uniq compare (List.map ms from))) s.conflicts),
                     s.faulted))

let fault_text = function
  | FedBack _ -> "FedBack" | OneHoleTwoUnknowns _ -> "OneHoleTwoUnknowns"
  | Unmeasured _ -> "Unmeasured"
(* How a run ended: block 0's verdict or the fault; then each other
   block's verdict, each hole Root made settled, and each fact Root
   holds. *)
let verdict_text s b = match List.assoc_opt b s.verdicts with
  | Some (Ok v) -> "answer " ^ content v | Some TakenBack -> "refused" | Some (Refused d) -> "refused by the rule, " ^ content d
  | None -> "undecided"
let ending s =
  let verdict = match s.faulted with
    | Some f -> "fault " ^ fault_text f
    | None -> verdict_text s 0 in
  let root = find_group s [] in
  let root_made = match root with Some g -> g.made | None -> [] in
  let classes = if s.faulted <> None then [] else
      List.sort compare (List.filter_map (fun x -> match x with
          | Described _ -> Some (hole_text x ^ " = " ^ (match settled_value language s [] x with Some v -> content v | None -> "open"))
          | Part _ -> None) root_made)
      @ List.filter_map (fun (b, _) -> if b = 0 then None else Some (Printf.sprintf "block %d %s" b (verdict_text s b)))
          (List.sort compare s.verdicts)
      @ (match root with
         | Some g -> List.sort compare (List.map (fun (f, t) -> Printf.sprintf "fact %d = %s" f (content t.holds)) g.facts)
         | None -> []) in
  (verdict, classes)
(* What a block that answers leaves with, at the step it leaves: each
   hole its group made, settled in its view. A refused block's store is
   the top of its lattice and is not read. *)
let left_with s b =
  let g = [ b + 1 ] in
  match find_group s g with
  | None -> ""
  | Some h -> String.concat ", " (List.sort compare (List.filter_map (fun x -> match x with
      | Described _ -> Some (hole_text x ^ " = " ^ (match settled_value language s g x with Some v -> content v | None -> "open"))
      | Part _ -> None) h.made))

let ints l = "[" ^ String.concat ";" (List.map string_of_int l) ^ "]"
let rec prog_text = function
  | Ret (Ok v) -> "ret " ^ content v | Ret (Refused v) -> "refuse " ^ content v | Ret TakenBack -> "taken back"
  | Ask (q, _) -> "ask " ^ datum_text q | Require (q, _, _) -> "require " ^ datum_text q
  | AtLeast _ -> "at_least" | FinalValue _ -> "final" | HeadOf (x, _) -> "head ?" ^ hole_text x
  | Bound _ -> "bound" | MakeHole (w, _) -> "make " ^ datum_text w | MakeDecided (w, _) -> "make! " ^ datum_text w
  | Tell (x, v, _) -> "tell ?" ^ hole_text x ^ " = " ^ content v | TellFact _ -> "tell fact"
  | Decide (_, v, _) -> "decide " ^ content v | Post (a, _) -> "post " ^ datum_text a
  | Attempt _ -> "attempt" | SettledValue (x, _) -> "settled ?" ^ hole_text x | WholeValue _ -> "whole"
  | KnownBy (a, _, _) -> "known by " ^ datum_text a
let kind_text = function
  | Root -> "root" | OfBlock _ -> "block" | Try _ -> "try" | Frame -> "frame" | Trial a -> "trial " ^ datum_text a | Round _ -> "round"
let show_state s =
  List.iter (fun g -> Printf.printf "    group %s up %s %s main %s binds %s made %d\n" (ints g.gid) (ints g.up) (kind_text g.kind_of_group)
      (match g.main with Some (Answered (Ok v)) -> content v | Some (Answered (Refused _)) -> "refused" | Some (Answered TakenBack) -> "taken back" | Some Failed -> "failed" | None -> "-")
      (String.concat ", " (List.map (fun e -> content e.one ^ "=" ^ content e.other ^ (if e.by_rule then "!" else "")) g.equations)) (List.length g.made)) s.groups;
  List.iter (fun g -> List.iter (fun x -> Printf.printf "    class of ?%s in %s: %s\n" (hole_text x) (ints g.gid)
      (String.concat ", " (List.map content (class_values language s g.gid x)))) g.made) s.groups;
  List.iter (fun g -> List.iter (fun x -> Printf.printf "    mark in %s: ?%s\n" (ints g.gid) (hole_text x)) g.kept_makers) s.groups;
  List.iter (fun g -> List.iter (fun a -> match a with Equated (x, y) -> Printf.printf "    posted in %s: %s = %s\n" (ints g.gid) (content x) (content y) | _ -> ()) g.posted) s.groups;
  List.iter (fun t -> Printf.printf "    task in %s at %s: %s%s\n" (ints t.group_of) (ints t.name) (prog_text t.program)
      (match equation_run t.stack with Some (a, b) -> " (equation " ^ content a ^ " = " ^ content b ^ ")" | None -> "")) s.tasks;
  Printf.printf "    choices %s waiting %d aside %d verdicts %s\n"
    (String.concat ", " (List.map (fun (g, a) -> ints g ^ datum_text a) s.choices)) (List.length s.awaiting) (List.length s.aside)
    (String.concat ", " (List.map (fun (b, r) -> string_of_int b ^ (match r with Ok v -> " ok " ^ content v | Refused _ -> " refused" | TakenBack -> " taken back")) s.verdicts))
let trace s0 =
  let rec go s i = Printf.printf "  state %d (%d steps)\n" i (List.length (steps language s)); show_state s;
    match steps language s with [] -> () | s' :: _ -> if i < 200 then go s' (i + 1) in
  go s0 0

(* The checks of every state (below), which `explore` runs. *)
let checks_of_a_state_hook : (state -> state list -> unit) ref = ref (fun _ _ -> ())
let checks_explaining_hook : (state -> (label * state) list -> unit) ref = ref (fun _ _ -> ())
(* The checks of ../necessary/ run on the named programs alone. *)
let checking = ref true

let cap = ref (try int_of_string (Sys.getenv "CAP") with Not_found -> 200_000)
let ill_formed = ref 0
let total_states = ref 0 and total_pairs = ref 0 and failures = ref 0 and cut_short = ref 0

(* ------------------------------------------------------------ the statements (Checks.v) *)

(* Two parts of a state are one where they hold the same bytes: a task's
   continuation is a function, which no Rocq function compares. *)
let same : Obj.t -> Obj.t -> Obj.t -> bool =
  fun _ a b -> try compare a b = 0 with Invalid_argument _ -> ms a = ms b
let same_v a b = same (Obj.repr ()) (Obj.repr a) (Obj.repr b)

(* Each check counts what it ran on, how many met its premises, and how
   many of those held, and the words it allocated, a count of its work
   that the machine's load does not move; the first it finds broken is
   printed. *)
type tally = { mutable ran : int; mutable met : int; mutable held : int; mutable words : float }
let tallies : (string, tally) Hashtbl.t = Hashtbl.create 64
let program_name = ref ""
(* `CHECKS=0` runs the search alone, to weigh what the checks cost. *)
let checks_wanted = Sys.getenv_opt "CHECKS" <> Some "0"
let tally name = match Hashtbl.find_opt tallies name with
  | Some t -> t | None -> let t = { ran = 0; met = 0; held = 0; words = 0. } in Hashtbl.add tallies name t; t
let count t v name show =
  t.ran <- t.ran + 1;
  match v with
  | PremiseFails -> ()
  | Held -> t.met <- t.met + 1; t.held <- t.held + 1
  | Broken ->
      t.met <- t.met + 1;
      if t.met - t.held = 1 then begin
        Printf.printf "BROKEN %s, in %s\n" name !program_name; show (); print_newline ()
      end
      else if Sys.getenv_opt "EVERY" <> None then Printf.printf "BROKEN %s, in %s\n" name !program_name
let measured name run =
  let w = Gc.minor_words () in let v = run () in (tally name).words <- (tally name).words +. Gc.minor_words () -. w; v
let record name run show = let v = measured name run in count (tally name) v name show
let verb = function
  | Ret _ -> "Ret" | Ask _ -> "Ask" | Require _ -> "Require" | AtLeast _ -> "AtLeast" | FinalValue _ -> "FinalValue"
  | HeadOf _ -> "HeadOf" | Bound _ -> "Bound" | MakeHole _ -> "MakeHole" | MakeDecided _ -> "MakeDecided" | Tell _ -> "Tell"
  | TellFact _ -> "TellFact" | Decide _ -> "Decide" | Post _ -> "Post" | Attempt _ -> "Attempt"
  | SettledValue _ | WholeValue _ -> "AtBarrier" | KnownBy _ -> "KnownBy"
(* A template's check, counted for every step and for the verb's. *)
let record_verb name t run show =
  let v = measured name run in count (tally name) v name show;
  let n = name ^ " " ^ verb t.program in count (tally n) v n (fun () -> ())
let shown label s () = Printf.printf "  %s:\n" label; show_state s
let task_shown t () = Printf.printf "  the task, in %s at %s: %s\n" (ints t.group_of) (ints t.name) (prog_text t.program)
let item_text = function
  | IGroup (g, u, k, _) -> Printf.sprintf "group %s up %s %s" (ints g) (ints u) (kind_text k)
  | ITask t -> Printf.sprintf "task in %s at %s: %s" (ints t.group_of) (ints t.name) (prog_text t.program)
  | IStepped t -> Printf.sprintf "stepped: the task at %s" (ints t.name)
  | IWaiter (_, t) -> Printf.sprintf "an attempt waiting, at %s" (ints t.name)
  | IChoice (g, a) -> Printf.sprintf "choice %s in %s" (datum_text a) (ints g)
  | IVerdict (b, _) -> Printf.sprintf "verdict of %d" b
  | IFact (g, f, v) -> Printf.sprintf "fact %d = %s in %s" f (content v.holds) (ints g)
  | IEquality (g, e) -> Printf.sprintf "equality %s = %s%s in %s" (content e.one) (content e.other) (if e.by_rule then ", decided" else "") (ints g)
  | IMade (g, x) -> Printf.sprintf "made ?%s in %s" (hole_text x) (ints g)
  | IPosted (g, Performed a) -> Printf.sprintf "posted %s in %s" (datum_text a) (ints g)
  | IPosted (g, Equated (a, b)) -> Printf.sprintf "posted %s = %s in %s" (content a) (content b) (ints g)
  | IMain (g, Failed, _) -> Printf.sprintf "%s failed" (ints g)
  | IMain (g, Answered _, e) -> Printf.sprintf "%s answered, ends %s" (ints g) (ints e)
  | IFrozen (g, _, v) -> Printf.sprintf "frozen at %s in %s" (content v) (ints g)
  | IKept (g, _) -> Printf.sprintf "a conflict kept in %s" (ints g)
  | IMark (g, x) -> Printf.sprintf "mark ?%s in %s" (hole_text x) (ints g)
  | IAside _ -> "set aside" | IConflict _ -> "a conflict"
(* The items of [l] that [ok] refuses. *)
let refused label ok l () =
  List.iter (fun i -> if not (ok i) then Printf.printf "  %s: %s\n" label (item_text i)) l

(* Items told apart by their bytes, each kept once. *)
module Items = Hashtbl.Make (struct type t = item let equal a b = same_v a b let hash = Hashtbl.hash end)

(* `well_formed`, kept for each state the search reaches and each step's
   end, which many checks read; a state a check builds is worked out each
   time. *)
module States = Hashtbl.Make (struct type t = state let equal = ( == ) let hash = Hashtbl.hash end)
let well_formed_of : bool States.t = States.create 1024
let keep_wf s = match States.find_opt well_formed_of s with
  | Some b -> b | None -> let b = well_formed language s in States.replace well_formed_of s b; b
let wf s = match States.find_opt well_formed_of s with Some b -> b | None -> well_formed language s

(* The information of each state the search reaches, worked out once
   (`inform`, Checks.v). *)
let informed : (Digest.t, information) Hashtbl.t = Hashtbl.create 1024
let info_of k s = match Hashtbl.find_opt informed k with
  | Some i -> i | None -> let i = inform language (items_of s) in Hashtbl.replace informed k i; i

(* What is checked of a state the search reaches. *)
let check_state k s =
  record "wf_reached" (fun () -> if keep_wf s then Held else Broken) (shown "the state" s);
  record "wf_clash_free" (fun () -> wf_clash_free_check language wf s) (shown "the state" s);
  record "wf_items" (fun () -> wf_items_check wf s (info_of k s)) (shown "the state" s);
  record "covered_refl" (fun () -> covered_refl_check language same wf s) (shown "the state" s);
  List.iter (fun m ->
      let show () = let (((g, a), b), r) = m in
        Printf.printf "  the meeting in %s of %s and %s%s\n" (ints g) (content a) (content b) (if r then ", decided" else "");
        shown "the state" s () in
      record "meeting_grows" (fun () -> meeting_grows_check language same s m)
        (fun () -> show (); let before = covered_b language same s and after = covered_b language same (meet language s m) in
                   refused "covered before, not after the meeting" (fun j -> not (before j) || after j) (items_of s) ());
      record "meeting_joins" (fun () -> meeting_joins_check language s m) show;
      record "meeting_reads_groups" (fun () -> meeting_reads_groups_check language same s m) show)
    (meetings_of language s)

(* What is checked of a step the search takes. *)
let check_step k s (lbl, s') =
  ignore (keep_wf s');
  record "wf_steps" (fun () -> wf_steps_check wf s s') (fun () -> shown "before" s (); shown "after" s' ());
  match lbl with
  | ByTask (_, t, raw) ->
      let show () = task_shown t (); shown "the state" s () in
      record_verb "local" t (fun () -> local_check language same wf s (info_of k s) t s') show;
      record_verb "grows" t (fun () -> grows_check language same wf s t s') (fun () -> show (); shown "after" s' ());
      let show_raw () = task_shown t (); shown "the step, before its end" raw () in
      record "ends_grow" (fun () -> ends_grow_check language same raw s') show_raw
  | ByDecision | ByFault -> ()

(* A node of the search: the state, the node it was reached from and the
   step that took it there; the parent chain is a run, state for state. *)
type node = { st : state; parent : Digest.t option; into : label option }

(* What is checked of the runs: [nodes] every state the search reached,
   [kids] the steps of propagation from each. *)
let check_runs (nodes : (Digest.t, node) Hashtbl.t) (kids : (Digest.t, Digest.t list) Hashtbl.t) =
  let node k = Hashtbl.find nodes k in
  let by_task n = match n.into with Some (ByTask _) -> true | _ -> false in
  (* the start of the run of propagation a node is on *)
  let roots : (Digest.t, Digest.t) Hashtbl.t = Hashtbl.create 1024 in
  let rec root k = match Hashtbl.find_opt roots k with
    | Some r -> r
    | None -> let n = node k in
        let r = match n.parent with Some p when by_task n -> root p | _ -> k in
        Hashtbl.replace roots k r; r in
  (* the run from its start to [k], [s0 :: H], as nodes *)
  let run k = let rec go k acc = let n = node k in
                if by_task n then (match n.parent with Some p -> go p (k :: acc) | None -> k :: acc) else k :: acc in
    go k [] in
  (* what is known derivable from each start: the items of every state of
     a run from it *)
  let sets : (Digest.t, unit Items.t) Hashtbl.t = Hashtbl.create 64 in
  Hashtbl.iter (fun k n -> let r = root k in
      let set = match Hashtbl.find_opt sets r with Some x -> x | None -> let x = Items.create 64 in Hashtbl.add sets r x; x in
      List.iter (fun i -> Items.replace set i ()) (items_of n.st)) nodes;
  let known : (Digest.t, item list) Hashtbl.t = Hashtbl.create 64 in
  Hashtbl.iter (fun r set -> Hashtbl.replace known r (Items.fold (fun i () acc -> i :: acc) set [])) sets;
  Hashtbl.iter (fun k n ->
      let s = n.st in
      let rk = run k in
      let rn = List.map (fun k -> (node k).st) rk in
      let s0 = List.hd rn in
      record "start_kept" (fun () -> start_kept_check language same wf rn s) (fun () -> shown "the start" s0 (); shown "the state" s ());
      (* proved (Ends.v): of the step that first reached each state *)
      (match n.into with
       | Some (ByTask (_, t, raw)) ->
           record "ends_read_groups" (fun () -> ends_read_groups_check language same raw s)
             (fun () -> task_shown t (); shown "the step, before its end" raw ())
       | _ -> ());
      (* a pair: each state with the one before it, and a state at rest
         with the start of its run where that is another *)
      let pairs = match n.parent with
        | Some p -> if root k <> k && root k <> p && resting language wf rn s then [ p; root k ] else [ p ]
        | None -> [] in
      List.iter (fun a ->
          let sa = (node a).st in
          List.iter (fun (t, v) ->
              record_verb "rises" t (fun () -> v)
                (fun () -> task_shown t (); shown "the less" sa (); shown "the more" s ()))
            (measured "rises" (fun () -> rises_checks language same (info_of a sa) (items_of s)));
          match (node a).parent with
          | Some p -> let sp = (node p).st in
              record "covered_transitive" (fun () -> covered_transitive_check language same wf sa s (items_of sp))
                (fun () -> shown "the items of" sp (); shown "the first" sa (); shown "the second" s ())
          | None -> ()) pairs;
      if resting language wf rn s then begin
        let kn = Hashtbl.find known (root k) in
        let show_run () = shown "the start" s0 (); shown "the state at rest" s () in
        record "run_covers" (fun () -> run_covers_check language same wf rn s) show_run;
        record "completeness" (fun () -> completeness_check language same wf rn kn s)
          (fun () -> show_run (); refused "derivable, not covered at rest" (covered_by_run_b language same rn (groups_in kn) s) kn ());
        let taken = List.filter_map (fun k -> let n = node k in match n.into, n.parent with
            | Some (ByTask (i, t, _)), Some p -> Some (((node p).st, i), t) | _ -> None) (List.tl rk) in
        record "left_by_its_step" (fun () -> left_by_its_step_check language same wf rn taken s) show_run;
        record "names_are_points" (fun () -> names_are_points_check language same wf rn kn s) show_run;
        (* the information: the state at rest, the states 1, 2, 4, ...
           steps before it on its run, and its start *)
        let rec sample d l acc = match l with
          | [] -> acc
          | [ a ] -> a :: acc
          | a :: rest -> sample (d + 1) rest (if d land (d - 1) = 0 then a :: acc else acc) in
        List.iter (fun a -> let sa = (node a).st in
            List.iter (fun (t, v) ->
                record_verb "closed" t (fun () -> v)
                  (fun () -> task_shown t (); shown "the information, a state of the run" sa (); show_run ();
                             match step_on language same (info_of a sa) t with
                             | Some e -> refused "added by the step, not covered at rest"
                                           (covered_by_run_b language same rn (groups_in (items_of e) @ groups_in kn) s) (items_of e) ()
                             | None -> ()))
              (measured "closed" (fun () -> closed_checks language same wf rn kn s (info_of a sa))))
          (sample 0 (List.rev rk) []);
        List.iter (fun ((t, a), v) ->
            record "rest_is_frontier" (fun () -> v)
              (fun () -> task_shown t (); shown "a state of the run that holds it" a (); show_run ()))
          (measured "rest_is_frontier" (fun () -> frontier_checks language same wf rn s));
        (* the steps of the run into the states sampled above, before their
           end, and their end *)
        List.iter (fun k -> let n = node k in match n.into with
            | Some (ByTask (_, _, r)) when k <> List.hd rk ->
                record "ends_covered" (fun () -> ends_covered_check language same wf rn s r n.st)
                  (fun () -> shown "the step, before its end" r (); show_run ())
            | _ -> ()) (sample 0 (List.rev rk) [])
      end) nodes;
  (* the states at rest each start reaches by propagation, each against
     the first *)
  let starts = Hashtbl.fold (fun k _ acc -> if root k = k then k :: acc else acc) nodes [] in
  List.iter (fun r ->
      let s0 = (node r).st in
      let seen = Hashtbl.create 64 in
      let rec reach k acc = if Hashtbl.mem seen k || not (Hashtbl.mem nodes k) then acc else begin
          Hashtbl.add seen k ();
          let sk = (node k).st in
          let acc = if at_rest_b language sk && fault_free_b language sk then k :: acc else acc in
          List.fold_left (fun acc k' -> reach k' acc) acc (try Hashtbl.find kids k with Not_found -> []) end in
      match List.rev (reach r []) with
      | first :: rest -> let s1 = (node first).st in
          List.iter (fun k -> let s2 = (node k).st in
                      record "propagation_ends_alike" (fun () -> ends_alike_check language same wf s0 s1 s2)
                        (fun () -> shown "the start" s0 (); shown "one end" s1 (); shown "another" s2 ())) rest
      | [] -> ()) starts

(* Every ending of every order; then local confluence over what it
   found. *)
(* ------------------------------------------------------------ the model's file

   What the model says of a program, for the Rust's tests of the
   reference (`MODEL=1`, the reference's README): written as the
   programs' values are. *)

let rec value_sexp v = match term v with
  | Atom n -> string_of_int n
  | Node (h, ps) -> "(node " ^ string_of_int h ^ String.concat "" (List.map (fun p -> " " ^ value_sexp p) ps) ^ ")"
  | HoleT x -> hole_sexp x
  | Next x -> "(next " ^ value_sexp x ^ ")"
  | Thr xs -> "(thr" ^ String.concat "" (List.map (fun p -> " " ^ value_sexp p) xs) ^ ")"
  | Loop k -> Printf.sprintf "(loop %d)" k
  | Sel y -> "(sel " ^ value_sexp y ^ ")"
  | Wrap x -> "(wrap " ^ value_sexp x ^ ")"
  | Checked k -> Printf.sprintf "(checked %d)" k
  | Asking k -> Printf.sprintf "(asking %d)" k
  | Whole (k, h) -> Printf.sprintf "(whole %d %s)" k (value_sexp h)
  | Settled h -> "(settled " ^ value_sexp h ^ ")"
  | Rounding k -> Printf.sprintf "(rounding %d)" k
and datum_sexp w = let (c, args) = undatum w in
  "(" ^ string_of_int c ^ String.concat "" (List.map (fun a -> " " ^ value_sexp a) args) ^ ")"
and hole_sexp = function
  | Described (b, Opened w) -> Printf.sprintf "(hole %d %s)" b (datum_sexp w)
  | Described (b, Decides w) -> Printf.sprintf "(decided %d %s)" b (datum_sexp w)
  | Part (x, h, i) -> Printf.sprintf "(part %s %d %d)" (hole_sexp x) h i

(* A fault, and for a value frozen that moved, what moved: the fact, by
   its number, or the hole. *)
let fault_sexp = function
  | FedBack (OnFact f, _) -> Printf.sprintf "(fault FedBack (fact %d))" f
  | FedBack (OnHole x, _) -> Printf.sprintf "(fault FedBack %s)" (hole_sexp x)
  | f -> "(fault " ^ fault_text f ^ ")"
let verdict_sexp s b = match List.assoc_opt b s.verdicts with
  | Some (Ok v) -> "(answer " ^ value_sexp v ^ ")" | Some TakenBack -> "refused"
  | Some (Refused d) -> "(refused-by " ^ value_sexp d ^ ")" | None -> "undecided"
let settled_sexp s g = function
  | Described _ as x -> Some (Printf.sprintf "(settled %s %s)" (hole_sexp x)
                                (match settled_value language s g x with Some v -> value_sexp v | None -> "open"))
  | Part _ -> None
(* The ending, as `ending` reads it, one line a part. *)
let ending_sexp s =
  match s.faulted with
  | Some f -> [ fault_sexp f ]
  | None ->
      let root = find_group s [] in
      (List.map (fun (b, _) -> Printf.sprintf "(block %d %s)" b (verdict_sexp s b)) (List.sort compare s.verdicts)
       @ (if List.mem_assoc 0 s.verdicts then [] else [ "(block 0 undecided)" ]))
      @ List.sort compare (List.filter_map (settled_sexp s []) (match root with Some g -> g.made | None -> []))
      @ (match root with
         | Some g -> List.sort compare (List.map (fun (f, t) -> Printf.sprintf "(fact %d %s)" f (value_sexp t.holds)) g.facts)
         | None -> [])
(* What a block that answers leaves with (`left_with`). *)
let left_sexp s b =
  match find_group s [ b + 1 ] with
  | None -> Printf.sprintf "(left %d)" b
  | Some h -> Printf.sprintf "(left %d%s)" b
                (String.concat "" (List.map (fun x -> " " ^ x) (List.sort compare (List.filter_map (settled_sexp s [ b + 1 ]) h.made))))
(* What a run does with each state it reaches, running: the model's
   counts (below). *)
let state_reached : (state -> unit) ref = ref (fun _ -> ())
(* What each block that answers left with, and a state it ends at, in
   the last run. *)
let last_leaves : string list ref = ref []
let last_end : state option ref = ref None
let explore ?(wf = true) s0 =
  let finals_found = ref [] in
  let seen : (Digest.t, Digest.t list * bool) Hashtbl.t = Hashtbl.create 1024 in
  let nodes : (Digest.t, node) Hashtbl.t = Hashtbl.create 1024 in
  let kids_by_task : (Digest.t, Digest.t list) Hashtbl.t = Hashtbl.create 1024 in
  let ends = ref [] and cut = ref false in
  let leaves = ref [] in
  let path_to = Sys.getenv_opt "PATHTO" and printed = ref false in
  let print_path fp =
    let rec chain fp acc = match (Hashtbl.find nodes fp).parent with Some p -> chain p (fp :: acc) | None -> fp :: acc in
    List.iteri (fun i k -> Printf.printf "  -- step %d\n" i; show_state (Hashtbl.find nodes k).st) (chain fp []) in
  if wf then (last_leaves := []; last_end := None);
  let stack = ref [ (fingerprint s0, s0, None, None) ] in
  while !stack <> [] do
    let (fp, s, parent, into) = List.hd !stack in
    stack := List.tl !stack;
    if not (Hashtbl.mem seen fp) then begin
      Hashtbl.replace nodes fp { st = s; parent; into };
      if wf then !state_reached s;
      if Hashtbl.length seen >= !cap then cut := true else begin
        if wf && not (keep_wf s) then begin
          incr ill_formed;
          if !ill_formed = 1 then (Printf.printf "  ILL FORMED:\n"; show_state s; print_path fp) end;
        if wf && checks_wanted then check_state fp s;
        let next = labelled_steps language s in
        if wf && checks_wanted then List.iter (check_step fp s) next;
        let states_next = List.map snd next in
        if wf && checks_wanted && !checking then measured "(the checks of ../necessary/)" (fun () -> !checks_of_a_state_hook s states_next);
        if (not wf) && checks_wanted && !checking then measured "(sources_commute and barrier_stays, inside the explaining runs)" (fun () -> !checks_explaining_hook s next);
        let faulty = s.faulted <> None in
        List.iter (fun s' -> List.iter (fun (b, r) ->
            if not (List.mem_assoc b s.verdicts) && s'.faulted = None && (match r with Ok _ -> true | _ -> false) then begin
              let e = (b, left_with s b) in if not (List.mem e !leaves) then leaves := e :: !leaves;
              if wf then (let l = left_sexp s b in if not (List.mem l !last_leaves) then last_leaves := l :: !last_leaves) end) s'.verdicts) states_next;
        if next = [] then begin
          if wf && !last_end = None then last_end := Some s;
          Hashtbl.add seen fp ([], faulty);
          finals_found := s :: !finals_found;
          let e = ending s in if not (List.mem e !ends) then ends := e :: !ends;
          (match path_to with
           | Some p when not !printed && (let (v, _) = e in String.length v >= String.length p && String.sub v 0 (String.length p) = p) ->
               printed := true; print_path fp
           | _ -> ())
        end else begin
          let kids = List.map (fun (l, s') -> (fingerprint s', s', Some fp, Some l)) next in
          Hashtbl.add seen fp (List.map (fun (k, _, _, _) -> k) kids, faulty);
          Hashtbl.add kids_by_task fp (List.filter_map (fun (k, _, _, l) -> match l with Some (ByTask _) -> Some k | _ -> None) kids);
          stack := kids @ !stack
        end
      end
    end
  done;
  if wf && checks_wanted && not !cut then check_runs nodes kids_by_task;
  (* every state that ends reaches one end, but where it faults: every two
     steps meet again, at the latest at the end (Newman's lemma, the run
     ending). [pairs] counts the states with two steps or more; [unmet]
     those that reach two ends that are no fault. *)
  let ends_of : (Digest.t, Digest.t list) Hashtbl.t = Hashtbl.create 1024 in
  let rec finals k = match Hashtbl.find_opt ends_of k with
    | Some e -> e
    | None ->
        let e = match Hashtbl.find_opt seen k with
          | Some ([], faulty) -> if faulty then [] else [ k ]
          | Some (ks, _) -> List.sort_uniq compare (List.concat_map finals ks)
          | None -> [] in
        Hashtbl.replace ends_of k e; e in
  let pairs = ref 0 and unmet = ref 0 and shown = ref false in
  Hashtbl.iter (fun k (kids, _) ->
      if List.length (List.sort_uniq compare kids) > 1 then begin
        incr pairs;
        if List.length (finals k) > 1 then begin
          incr unmet;
          if Sys.getenv_opt "UNMET" <> None && not !shown then begin
            shown := true;
            Printf.printf "  UNMET from:\n"; show_state (Hashtbl.find nodes k).st;
            List.iter (fun e -> Printf.printf "  ends in:\n"; show_state (Hashtbl.find nodes e).st) (finals k)
          end
        end
      end) seen;
  (* each block leaves with one store in every order *)
  let ends = List.rev !ends in
  let two_stores = List.exists (fun (b, w) -> List.exists (fun (b', w') -> b = b' && w <> w') !leaves) !leaves in
  let ends = if two_stores then ends @ List.map (fun (b, w) -> (Printf.sprintf "block %d left with %s" b w, [])) (List.rev !leaves) else ends in
  (ends, !cut, Hashtbl.length seen, !pairs, !unmet, !finals_found)

(* ------------------------------------------------------------ the statements of ../necessary/

   Each is checked on every state, or every step, the search reaches,
   running; the explanation's on every end of the same program run
   explaining. A tally counts where the premises held and where the
   statement failed, and the first failure is printed. *)

let blocks = ref [ 0 ]
(* A statement whose premises the caller has read: it holds or not. *)
let tally title = title
let note title ok show = record title (fun () -> if ok then Held else Broken) show

(* Layer 2: a step reads no list's order. Every list of the state reversed
   (a layer's facts are one entry per fact, `facts_apart`): the steps are
   the same up to `alike`. *)
let alike_steps_alike = tally "alike_steps_alike (every list reversed)"
let reversed s =
  { s with tasks = List.rev s.tasks; awaiting = List.rev s.awaiting; choices = List.rev s.choices; aside = List.rev s.aside;
           verdicts = List.rev s.verdicts; conflicts = List.rev s.conflicts;
           groups = List.rev_map (fun g -> { g with facts = List.rev g.facts; equations = List.rev g.equations; made = List.rev g.made;
                                                    posted = List.rev g.posted; frozen = List.rev g.frozen;
                                                    met_here = List.rev g.met_here; kept_makers = List.rev g.kept_makers; trials_given_up = List.rev g.trials_given_up }) s.groups }
(* What a trial set aside, read as `alike` reads it (`saved_alike`): its
   lists as multisets, and in each group and task its own lists too. *)
let sort_ms l = List.sort (fun a b -> compare (ms a) (ms b)) l
let normal_group g =
  { g with facts = sort_ms g.facts; equations = sort_ms g.equations; made = sort_ms g.made; posted = sort_ms g.posted;
           frozen = sort_ms g.frozen; met_here = sort_ms g.met_here;
           kept_makers = sort_ms g.kept_makers; trials_given_up = sort_ms g.trials_given_up }
let normal_task t = { t with depends = sort_ms t.depends }
let rec normal_saved (Saved (ts, gs, ws, cs, xs)) =
  Saved (sort_ms (List.map normal_task ts), sort_ms (List.map normal_group gs),
         sort_ms (List.map (fun ((a, k), t) -> ((a, k), normal_task t)) ws), sort_ms cs,
         sort_ms (List.map (fun (Aside (n, w)) -> Aside (n, normal_saved w)) xs))
let normal_aside s = { s with aside = List.map (fun (Aside (n, w)) -> Aside (n, normal_saved w)) s.aside }
(* An equation task is read by the two classes it joins (`holds_task`),
   which the fingerprint, reading tasks as bytes, does not: a step whose
   ends differ only in equation tasks and the pairs a tell met is no
   failure of the statement. *)
let without_equations s =
  { s with tasks = List.filter (fun t -> not (in_equation t.stack)) s.tasks }
let prints_of next = List.sort_uniq compare (List.map (fun s' -> fingerprint (without_equations (normal_aside s'))) next)
let step_prints s = prints_of (steps language s)

(* Layer 2: a group's decision, where it has one: its own step, else its
   barrier's. *)
let decision s g =
  if g = [] || not (settled language s g) then None else
  match own_step language s g with
  | Some d -> Some d
  | None -> if ready_barrier language s g then barrier_step language s g else None
let inside_key s g =
  ms (List.sort compare (List.map task_key (List.filter (fun t -> within s t.group_of g) s.tasks)),
      List.sort compare (List.map group_key (List.filter (fun h -> within s h.gid g) s.groups)),
      List.sort compare (List.filter (fun (c, _) -> within s c g) s.choices))
let settled_stays = tally "barrier_stays: still ready"
let own_settled_stays = tally "a group's own step still ready (not in the set: it may come undone)"
let decision_stays = tally "barrier_stays and own steps: the same decision"

(* Layer 2: a task that cannot step stays so while nothing it waits on
   changes: what a target is, as a task's step reads it. *)
let waits_on_is_enough = tally "waits_on_is_enough"
let target_view s g x = ms (frozen_at s g x, match x with
  | OnFact f -> ms (Option.map (fun t -> t.holds) (held language s g f), gone s (language.owner f), conflicting_in language s g (OnFact f))
  | OnHole y -> ms (List.sort_uniq compare (class_of s g (hv y)), made_around s g y, decision_of language s g y, conflicting_in language s g (OnHole y)))
let rec index_of p i = function [] -> None | x :: rest -> if p x then Some (i, x) else index_of p (i + 1) rest
(* The task [t] in [l]: a step leaves the tasks it does not touch as
   they were, so the same object is looked for first, then the same
   bytes. *)
let task_in t key l = match index_of (fun u -> u == t) 0 l with
  | Some x -> Some x
  | None -> let k = Lazy.force key in index_of (fun u -> task_key u = k) 0 l

(* `takes_tell_stays` (../necessary/Waits.v): where a tell of a block's
   fact is taken stays while its group's chain does. *)
let takes_tell_stays = tally "takes_tell_stays"
(* Its two premises (../necessary/TakesTell.v): every state reached keeps
   its structure, and a step keeps what a tell reads of the kind of every
   group it keeps. *)
let reached_structured = tally "reached_structured"
(* `running_sources_none` (../necessary/AlikeHeadSteps.v): a running run
   keeps no sources in its tasks. *)
let running_sources_none = tally "running_sources_none"
(* `rests_with_one_head` (../fixpoint/lemmas/Assembly.v): a state at rest,
   running, holds no class of two heads outside a failed group. *)
let rests_with_one_head = tally "rests_with_one_head"
let kinds_stay = tally "kinds_stay"
let tell_role k = ((match k with Trial _ | Round _ -> true | _ -> false), (match k with Try b -> Some b | _ -> None))

(* Layer 3: nothing of a trial's frame outside the trial moves while the
   trial is open. *)
let frame_untouched = tally "frame_untouched"
let frame_outside s c n =
  (List.sort compare (List.map (fun h -> ms h) (List.filter (fun h -> within s h.gid c && not (within s h.gid n)) s.groups)),
   List.sort compare (List.map task_key (List.filter (fun t -> within s t.group_of c && not (within s t.group_of n)) s.tasks)),
   List.sort compare (List.filter (fun (c', _) -> within s c' c && not (within s c' n)) s.choices))
let is_trial s n = match find_group s n with Some h -> (match h.kind_of_group with Trial _ -> true | _ -> false) | None -> false

(* Layer 2: two values of one head in one class have their parts in one
   class, part by part, where no equation task runs, in every group's
   view that has not failed, of a class that met no conflict and whose
   values with a head have one head over one number of parts
   (`one_head_parts_one`): a class that met a conflict, and
   explaining a group that failed, take in what is told of them and meet
   it no more. *)
let one_head_parts_one = tally "one_head_parts_one"
(* The view a statement reads met, in a group that has not failed: two
   values of one head in a class that met no conflict and whose values
   with a head have one head over one number of parts have their parts in
   one class. *)
let view_broken s g =
  let sides = List.sort_uniq compare (List.concat_map (fun e -> [ e.one; e.other ]) (store_at s g)) in
  List.exists (fun v ->
      match language.shape_of v with
      | HeadOver (k, ps) ->
          let cl = class_of s g v in
          not (marked s g (OfValue v))
          && List.for_all (fun u -> match language.shape_of u with
                                    | HeadOver (k', us) -> head_key k' = head_key k && List.length us = List.length ps
                                    | _ -> true) cl
          && List.exists (fun w -> match language.shape_of w with
                                   | HeadOver (_, qs) -> List.exists2 (fun p q -> not (same_class s g p q)) ps qs
                                   | _ -> false) cl
      | _ -> false) sides
(* Every pair of one head over as many parts posted on a group's chain
   has its parts in one class of the group's view. *)
let posts_broken s g =
  List.exists (fun j ->
      List.exists (function
          | Equated (x, y) ->
              (match language.shape_of x, language.shape_of y with
               | HeadOver (k, xs), HeadOver (k', ys) when head_key k = head_key k' && List.length xs = List.length ys ->
                   List.exists2 (fun p q -> not (same_class s g p q)) xs ys
               | _ -> false)
          | _ -> false) (posted_of s j)) (chain s g)
(* `reached_met`, the premise of `one_head_parts_one_holds`
   (../necessary/Classes.v): on every state, equation tasks running or
   not, every view met and every post. *)
let reached_met = tally "reached_met"
let heads_parts s =
  let no_equation = List.for_all (fun t -> not (in_equation t.stack)) s.tasks in
  List.iter (fun h ->
      let g = h.gid in
      let view = not (failed_at s g) && view_broken s g in
      if no_equation && not (failed_at s g) then
        note one_head_parts_one (not view) (fun () -> Printf.printf "  group %s, in:\n" (ints g); show_state s);
      note reached_met (not view && not (posts_broken s g)) (fun () -> Printf.printf "  group %s, in:\n" (ints g); show_state s))
    s.groups

(* What a barrier's decision reads, kept by a step beside it
   (`reads_kept`, ../necessary/Barrier.v): everything inside the barrier's
   frame, each with its chain; the groups around the frame; and Root but
   the facts of a block that left by the step. *)
let beside_keeps_reads = tally "beside_keeps_reads"
let reads_kept s s2 g =
  let home = frame_of s g in
  let inside st x = within st x home in
  let same f l l2 = ms (List.filter (fun e -> inside s2 (f e)) l2) = ms (List.filter (fun e -> inside s (f e)) l) in
  let root = match find_group s [], find_group s2 [] with
    | Some h, Some h2 ->
        ms { h2 with facts = h.facts } = ms h
        && List.for_all (fun f -> gone s (language.owner f) <> gone s2 (language.owner f)
                                  || ms (List.assoc_opt f h.facts) = ms (List.assoc_opt f h2.facts))
             (List.map fst h.facts @ List.map fst h2.facts)
    | _ -> false in
  same (fun t -> t.group_of) s.tasks s2.tasks
  && same (fun h -> h.gid) s.groups s2.groups
  && same fst s.choices s2.choices
  && same (fun ((a, _), _) -> a) s.awaiting s2.awaiting
  && same (fun (Aside (n, _)) -> n) s.aside s2.aside
  && List.for_all (fun h -> not (inside s h.gid) || chain s2 h.gid = chain s h.gid) s.groups
  && List.for_all (fun y -> y = [] || ms (find_group s2 y) = ms (find_group s y)) (chain s home)
  && root && s2.mode_of = s.mode_of
  && List.for_all (fun (b, _) -> gone s2 b) s.verdicts

(* `BREAK=name` breaks the check of that name on purpose, to show it runs
   and can fail; each check says how it is broken. *)
let breaking name = Sys.getenv_opt "BREAK" = Some name

(* What a track's checks file registers beyond a check of each state:
   a check of each barrier's decision, with its state and its group;
   a check of each state of an explaining run; and a check at the end of
   each run of a named program, running and then explaining. *)
let barrier_checks : (state -> int list -> state -> unit) list ref = ref []
let add_barrier_check c = barrier_checks := !barrier_checks @ [ c ]
let explaining_checks : (state -> unit) list ref = ref []
let add_explaining_check c = explaining_checks := !explaining_checks @ [ c ]
let run_end_checks : (unit -> unit) list ref = ref []
let add_run_end_check c = run_end_checks := !run_end_checks @ [ c ]
let run_ended () = List.iter (fun c -> c ()) !run_end_checks

(* A group's decision against every other step of [s]: still ready, and
   the same inside the group. *)
let decisions_stay settled_stays own_settled_stays decision_stays s next =
    List.iter (fun h ->
        match decision s h.gid with
        | None -> ()
        | Some d ->
            let g = h.gid in
            let mine = step_ends language d in
            let mine_print = fingerprint mine in
            let barrier = own_step language s g = None in
            if barrier then List.iter (fun c -> c s g mine) !barrier_checks;
            List.iter (fun s2 ->
                if s2.faulted = None && fingerprint s2 <> mine_print && find_group s2 g <> None && not (failed_at s2 g) then begin
                  if barrier && fault_now language s2 = None then
                    note beside_keeps_reads (reads_kept s s2 g) (fun () ->
                        Printf.printf "  group %s, a barrier in:\n" (ints g); show_state s; Printf.printf "  beside it:\n"; show_state s2);
                  match decision s2 g with
                  | None -> note (if own_step language s g = None then settled_stays else own_settled_stays) false (fun () ->
                        Printf.printf "  group %s, ready in:\n" (ints g); show_state s; Printf.printf "  not after:\n"; show_state s2)
                  | Some d2 ->
                      note (if own_step language s g = None then settled_stays else own_settled_stays) true (fun () -> ());
                      note decision_stays (inside_key mine g = inside_key (step_ends language d2) g) (fun () ->
                          Printf.printf "  group %s decides in:\n" (ints g); show_state s; Printf.printf "  otherwise after:\n"; show_state s2;
                          let depends st = List.iter (fun t -> if within st t.group_of g then
                              Printf.printf "    the task at %s rests on %d sources\n" (ints t.name) (List.length t.depends)) st.tasks in
                          Printf.printf "  decided there:\n"; depends mine; Printf.printf "  decided after:\n"; depends (step_ends language d2))
                end)
              next) s.groups



(* The states one program reaches, kept where PAIRS is set. *)
let reached_states : (state * state list) list ref = ref []
(* The checks a track adds, each in a file of its own
   (`checks_<track>.ml`, compiled after this one and before run.ml): each
   registers a check of every state the named programs reach, running,
   with its successors. *)
let state_checks : (state -> state list -> unit) list ref = ref []
let add_state_check c = state_checks := !state_checks @ [ c ]
let checks_of_a_state s next =
  List.iter (fun c -> c s next) !state_checks;
  if Sys.getenv_opt "PAIRS" <> None then reached_states := (s, next) :: !reached_states;
  heads_parts s;
  if s.faulted = None then begin
    note alike_steps_alike (prints_of next = step_prints (reversed s)) (fun () ->
        show_state s;
        let one s' = List.iter (fun s'' -> Printf.printf "  -- a step:\n"; show_state s'') (steps language s') in
        Printf.printf "  its steps:\n"; one s; Printf.printf "  reversed, its steps:\n"; one (reversed s));
    decisions_stay settled_stays own_settled_stays decision_stays s next;
    List.iteri (fun i t ->
        if step_task language s i t = None && not (failed_at s t.group_of) then begin
          let k = lazy (task_key t) and g = t.group_of in
          let ws = waits_on language s t in
          List.iter (fun s2 ->
              if s2.faulted = None then
                match task_in t k s2.tasks with
                | Some (i2, u) when not (failed_at s2 g) && chain s g = chain s2 g
                                    && List.for_all (fun x -> target_view s g x = target_view s2 g x) ws ->
                    note waits_on_is_enough (step_task language s2 i2 u = None) (fun () ->
                        Printf.printf "  the task at %s waits in:\n" (ints t.name); show_state s; Printf.printf "  steps after:\n"; show_state s2)
                | _ -> ())
            next
        end) s.tasks;
    List.iter (fun t ->
        match t.program with
        | TellFact (f, _, _) ->
            let g = t.group_of in
            if not (failed_at s g) && not (takes_tell language s g f) then
              List.iter (fun s2 ->
                  if s2.faulted = None && not (failed_at s2 g) && chain s g = chain s2 g then
                    note takes_tell_stays (not (takes_tell language s2 g f)) (fun () ->
                        Printf.printf "  group %s, in:\n" (ints g); show_state s; Printf.printf "  takes the tell after:\n"; show_state s2))
                next
        | _ -> ()) s.tasks;
    note reached_structured (groups_apart s && parents_held s && chains_reach_root s && root_held s && tasks_in_groups s)
      (fun () -> show_state s);
    if s.mode_of = Running then
      note running_sources_none (List.for_all (fun t -> t.depends = []) s.tasks) (fun () -> show_state s);
    if s.mode_of = Running && at_rest_b language s && fault_free_b language s then
      note rests_with_one_head (one_head_each_b language s) (fun () -> show_state s);
    List.iter (fun s2 ->
        List.iter (fun h ->
            let y = h.gid in
            if List.exists (fun k -> k.gid = y) s2.groups then
              note kinds_stay (tell_role (kind_at s2 y) = tell_role (kind_at s y)) (fun () ->
                  Printf.printf "  group %s, in:\n" (ints y); show_state s; Printf.printf "  after:\n"; show_state s2))
          s.groups)
      next;
    List.iter (fun h ->
        match h.kind_of_group with
        | Trial _ ->
            let n = h.gid in
            let c = up_of s n in
            let before = frame_outside s c n in
            (* the trial's own steps: of a task inside it, or a decision of
               a group inside it (`trials_step`, necessary/Trials.v) *)
            let inside g = within s g n in
            let own =
              if s.faulted <> None || fault_now language s <> None then [] else
              List.filter_map (fun (i, t) -> if inside t.group_of then Option.map (step_ends language) (step_task language s i t) else None)
                (List.mapi (fun i t -> (i, t)) s.tasks)
              @ List.filter_map (fun k -> if inside k.gid then Option.map (step_ends language) (group_decision language s k.gid) else None)
                  s.groups in
            List.iter (fun s2 ->
                if s2.faulted = None && is_trial s2 n then
                  note frame_untouched (frame_outside s2 c n = before) (fun () ->
                      Printf.printf "  trial %s, in:\n" (ints n); show_state s; Printf.printf "  then:\n"; show_state s2))
              own
        | _ -> ()) s.groups
  end
let () = checks_of_a_state_hook := checks_of_a_state

(* Layer 2, `alike_steps_alike` as stated: two states a run reaches,
   alike, where one has a step that leaves a state alike to none the
   other runs to. Every list reversed is one such pair; these are the
   others, among the states one program reaches, with PAIRS set. Each
   step is counted by its case of the assembly
   (`../necessary/AlikeAssembly.v`): the verb of a task's step, a group's
   own step, the barrier's step, or the fault.

   `alike` is read as an equivalence: each state joins the class of the
   first state of its class it is alike to, so `alike_b` runs once for
   each state and class, not for each pair. A step of one state is
   matched where its end's class is among the classes the other runs to.
   Before a pair is said to break, the two are compared themselves.

   `BREAK=alike_steps_alike` breaks it on purpose: the end of every step
   loses its first task, which no run of the other state loses. *)
let alike_pairs = tally "alike_steps_alike (pairs of states reached)"
let alike_case kind = "alike_steps_alike (pairs of states reached) " ^ kind
(* Two alike states a run reaches hold the same fault, or none
   (`alike_faults_alike`, `../necessary/AlikeAssembly.v`): what the tell
   track's cases take as `fault_free s2`, and the fault's case. *)
let alike_faults = tally "alike states fault alike (pairs of states reached)"
let check_alike_pairs () =
  let both a b = alike_b language same a b && alike_b language same b a in
  (* what `alike` compares exactly: of each group outside a failed one,
     what `group_alike_top` reads but its facts; each task outside a
     failed group but an equation's, with what it read as a set; the
     groups waited for and the choices; the verdicts, the fault and the
     mode. Only states that agree on it are compared. *)
  let key s =
    let uniq l = List.sort_uniq compare l in
    let group h =
      if failed_above s h.gid then None
      else if h.main = Some Failed then Some (ms (h.gid, h.up, ms h.kind_of_group))
      else Some (ms (h.gid, h.up, ms h.kind_of_group, h.opened_at, h.main, h.ends, uniq h.frozen,
                     uniq (List.filter (function Performed _ -> true | Equated _ -> false) h.posted), uniq h.kept_makers)) in
    let task t =
      if failed_at s t.group_of || in_equation t.stack then None
      else Some (ms (t.program, t.stack, t.asked, t.group_of, t.name, t.works_for, t.origin_of, uniq (List.map ms t.depends))) in
    ms (List.sort compare (List.filter_map group s.groups), uniq (List.filter_map task s.tasks),
        uniq (List.filter_map (fun ((g, _), _) -> if failed_at s g then None else Some g) s.awaiting),
        uniq (List.filter (fun (g, _) -> not (failed_at s g)) s.choices), List.sort compare s.verdicts,
        ms s.faulted, ms s.mode_of) in
  (* the classes: for each key, the first state of each class *)
  let firsts : (string, (state * int) list) Hashtbl.t = Hashtbl.create 1024 in
  let classes = ref 0 in
  let class_of s =
    let k = key s in
    let known = try Hashtbl.find firsts k with Not_found -> [] in
    match List.find_opt (fun (r, _) -> both s r) known with
    | Some (_, c) -> c
    | None -> let c = !classes in incr classes; Hashtbl.replace firsts k ((s, c) :: known); c in
  (* the graph the search walked: each state by its fingerprint, with its
     class and the fingerprints of its steps *)
  let graph : (Digest.t, state * int * Digest.t list) Hashtbl.t = Hashtbl.create 1024 in
  List.iter (fun (s, next) -> let k = fingerprint s in
              if not (Hashtbl.mem graph k) then Hashtbl.replace graph k (s, class_of s, List.map fingerprint next)) !reached_states;
  let class_at k s = match Hashtbl.find_opt graph k with Some (_, c, _) -> c | None -> class_of s in
  (* the classes the state [k] runs to, itself included *)
  let reach k =
    let seen = Hashtbl.create 64 and reached = Hashtbl.create 64 in
    let rec go = function
      | [] -> ()
      | x :: rest ->
          if Hashtbl.mem seen x then go rest else begin
            Hashtbl.add seen x ();
            match Hashtbl.find_opt graph x with
            | Some (_, c, kids) -> Hashtbl.replace reached c (); go (kids @ rest)
            | None -> go rest
          end in
    go [ k ]; reached in
  let broken = Sys.getenv_opt "BREAK" = Some "alike_steps_alike" in
  let ending s' = if broken then (match s'.tasks with _ :: rest -> { s' with tasks = rest } | [] -> s') else s' in
  (* each step of [s], with its case, the class of its end and its end *)
  let steps_of s =
    let ended kind s' = let s' = ending s' in
      (kind, (if broken then class_of s' else class_at (fingerprint s') s'), s') in
    match fault_now language s with
    | Some f -> [ ended "the fault" (with_fault s f) ]
    | None ->
        List.concat (List.mapi (fun i t -> match step_task language s i t with
            | Some s' -> [ ended (verb t.program) (step_ends language s') ]
            | None -> []) s.tasks) @
        List.filter_map (fun h -> match group_decision language s h.gid with
            | Some s' -> Some (ended (if own_step language s h.gid <> None then "a group's own step" else "the barrier's step")
                                 (step_ends language s'))
            | None -> None) s.groups in
  let members : (int, Digest.t) Hashtbl.t = Hashtbl.create 1024 in
  Hashtbl.iter (fun k (s, c, _) -> if s.faulted = None then Hashtbl.add members c k) graph;
  let classes_seen = Hashtbl.create 1024 in
  Hashtbl.iter (fun c _ ->
      if not (Hashtbl.mem classes_seen c) then begin
        Hashtbl.add classes_seen c ();
        match Hashtbl.find_all members c with
        | [] | [ _ ] -> ()
        | ks ->
            let stepped = List.map (fun k -> let (s, _, _) = Hashtbl.find graph k in (k, s, steps_of s)) ks in
            let faults = List.map (fun (k, s, _) -> (k, fault_now language s)) stepped in
            List.iter (fun (k2, s2, _) ->
                let later = reach k2 in
                List.iter (fun (k1, s1, ends) ->
                    if k1 <> k2 then
                      note alike_faults (List.assoc k1 faults = List.assoc k2 faults) (fun () ->
                          Printf.printf "  reached, %s:\n" (match List.assoc k1 faults with Some f -> fault_text f | None -> "no fault");
                          show_state s1;
                          Printf.printf "  reached, alike, %s:\n" (match List.assoc k2 faults with Some f -> fault_text f | None -> "no fault");
                          show_state s2);
                    if k1 <> k2 then begin
                      let missed = List.filter (fun (_, c', _) -> not (Hashtbl.mem later c')) ends in
                      (* a pair said to break is compared itself first *)
                      if missed = [] || both s1 s2 then begin
                        let show s1' () =
                          Printf.printf "  reached:\n"; show_state s1; Printf.printf "  reached, alike:\n"; show_state s2;
                          Printf.printf "  the step, none the second runs to alike to it:\n"; show_state s1' in
                        List.iter (fun (kind, c', s1') -> note (alike_case kind) (Hashtbl.mem later c') (show s1')) ends;
                        note alike_pairs (missed = []) (match missed with (_, _, s1') :: _ -> show s1' | [] -> fun () -> ())
                      end
                    end) stepped) stepped
      end) members

(* Layer 4: the explanation, on every end of the program run explaining,
   beside how it ends running. Two conflicts are alike where they met the
   same and their places are one set (`conflict_alike`). *)
(* Two steps of tasks, explaining, taken in either order: states `alike`
   (Checks.v's `alike_b`), which reads where each thing comes from as a
   set. *)
let sources_commute = tally "sources_commute"
let commuting s next =
  heads_parts s;
  if s.faulted = None && fault_now language s = None then begin
    (* every task's step, before its end: the explanation takes one, and
       the statement is of any two *)
    ignore next;
    let moves = List.concat (List.mapi (fun i t -> match step_task language s i t with Some s' -> [ (t, s') ] | None -> []) s.tasks) in
    let after s' t = match task_in t (lazy (task_key t)) s'.tasks with
      | Some (i, u) -> step_task language s' i u | None -> None in
    let rec pairs = function
      | [] -> ()
      | (t, st) :: rest ->
          List.iter (fun (u, su) ->
              match after st u, after su t with
              | Some a, Some b ->
                  note sources_commute (alike_b language same (step_ends language a) (step_ends language b))
                    (fun () -> Printf.printf "  the tasks at %s and %s, in:\n" (ints t.name) (ints u.name); show_state s;
                               Printf.printf "  one way:\n"; show_state (step_ends language a); Printf.printf "  the other:\n"; show_state (step_ends language b))
              | _ -> ())
            rest;
          pairs rest in
    pairs moves
  end
let explaining_settled_stays = tally "barrier_stays, explaining: still ready"
let explaining_own_settled_stays = tally "a group's own step still ready, explaining"
let explaining_decision_stays = tally "barrier_stays and own steps, explaining: the same decision"
(* The lemmas `explains_every_refusal` and `explains_only_refusals` are
   proved from (necessary/Explanation.v), per block: what the explanation
   keeps of a block, and whether one of it rests on no other conflict. *)
let rests l = List.exists (function AfterConflict _ -> true | _ -> false) l
let kept_of s b =
  List.filter (in_work b) s.conflicts
  @ List.concat_map (fun h -> if block_around s h.gid = b
                               then (match find_group s h.gid with Some k -> List.map fst k.met_here | None -> [])
                               else []) s.groups
let rooted_in s b = List.exists (fun (Conflict (_, from)) -> not (rests from)) (kept_of s b)
let roots_of s b = List.filter is_root (explanation_of language s b)
let explaining_keeps_a_root = tally "explaining_keeps_a_root"
let refused_where_the_run_is = tally "refused_where_the_run_is"
let answers_where_the_run_does = tally "answers_where_the_run_does"
let alike_steps_alike_explaining = tally "alike_steps_alike (every list reversed), explaining"
let () = checks_explaining_hook := (fun s next ->
    commuting s next;
    (* explaining, the one step taken reads no list's order either: past a
       conflict the work goes on, so a group inside a group that met it is
       still compared *)
    if s.faulted = None then
      note alike_steps_alike_explaining (prints_of (List.map snd next) = step_prints (reversed s)) (fun () ->
          show_state s;
          let one s' = List.iter (fun s'' -> Printf.printf "  -- a step:\n"; show_state s'') (steps language s') in
          Printf.printf "  its step:\n"; one s; Printf.printf "  reversed, its step:\n"; one (reversed s));
    List.iter (fun c -> c s) !explaining_checks;
    List.iter (fun b ->
        let v = List.assoc_opt b s.verdicts in
        note explaining_keeps_a_root
          ((rooted_in s b && (v = None || v = Some TakenBack)) || (kept_of s b = [] && v <> Some TakenBack))
          (fun () -> Printf.printf "  block %d:\n" b; show_state s))
      !blocks;
    if s.faulted = None then
      decisions_stay explaining_settled_stays explaining_own_settled_stays explaining_decision_stays s (List.map snd next))
let roots_order_free = tally "roots_order_free"
let explains_every_refusal = tally "explains_every_refusal"
let explanation_faults_as_the_run = tally "explanation_faults_as_the_run"
let explains_only_refusals = tally "explains_only_refusals"
let roots_key s =
  List.sort_uniq compare (List.map (fun (Conflict (w, from)) -> ms (w, List.sort_uniq compare (places_of from))) (roots language s))
let rec met_text = function
  | Clash f -> "clash " ^ string_of_int f | Unequal -> "unequal" | Unmet _ -> "unmet"
  | Cycle -> "cycle" | Stuck _ -> "stuck" | Unanswered a -> "unanswered " ^ datum_text a | GivenUp -> "given up"
and conflicts_text l = String.concat "; " (List.map (fun (Conflict (w, from)) ->
    met_text w ^ " at " ^ String.concat "," (List.map (function Some p -> string_of_int p.statement | None -> "-") (List.sort_uniq compare (places_of from))))
    l)
and roots_text s = conflicts_text (roots language s)
let explain running_ends =
  let s0 = start language Explaining !blocks [] in
  let _, cut, _, pairs, unmet, every_end = explore ~wf:false s0 in
  run_ended ();
  if not cut then begin
    ignore (pairs, unmet);
    (* an explaining run faults only where the run faults, with the same
       fault *)
    List.iter (fun e -> match e.faulted with
        | Some f ->
            note explanation_faults_as_the_run
              (List.for_all (fun (v, _) -> v = "fault " ^ fault_text f) running_ends)
              (fun () -> Printf.printf "  the explanation faults %s; the run ends: %s\n" (fault_text f)
                           (String.concat "; " (List.map fst running_ends)); show_state e)
        | None -> ()) every_end;
    let finals = List.filter (fun e -> e.faulted = None) every_end in
    (match finals with
     | f :: rest ->
         let k = roots_key f in
         note roots_order_free (List.for_all (fun e -> roots_key e = k) rest) (fun () ->
             List.iter (fun e -> Printf.printf "  roots: %s\n" (roots_text e)) (f :: rest))
     | [] -> ());
    let starts p v = String.length v >= String.length p && String.sub v 0 (String.length p) = p in
    (* a block's verdict in a running end: block 0's is the end's, each
       other's a line "block b ..." *)
    let verdict_in (v, classes) b =
      if b = 0 then v else
        let p = Printf.sprintf "block %d " b in
        match List.find_opt (starts p) classes with
        | Some c -> String.sub c (String.length p) (String.length c - String.length p)
        | None -> "undecided" in
    List.iter (fun e ->
        List.iter (fun b ->
            let ve = verdict_text e b and roots = roots_of e b in
            List.iter (fun r ->
                let vr = verdict_in r b in
                if vr = "refused" then begin
                  note refused_where_the_run_is (ve = "refused") (fun () ->
                      Printf.printf "  block %d: refused running, %s explaining\n" b ve);
                  note explains_every_refusal (roots <> []) (fun () ->
                      Printf.printf "  block %d is refused and its explanation has no root\n" b; show_state e)
                end;
                if starts "answer" vr then begin
                  note answers_where_the_run_does (starts "answer" ve) (fun () ->
                      Printf.printf "  block %d: %s running, %s explaining\n" b vr ve);
                  note explains_only_refusals (roots = []) (fun () ->
                      Printf.printf "  block %d answers; its explanation's roots: %s\n" b (conflicts_text roots))
                end)
              running_ends)
          !blocks)
      finals
  end

(* The rest of the model's file: the explanation's roots and the counts. *)
let rec met_sexp = function
  | Clash f -> Printf.sprintf "(clash %d)" f | Unequal -> "unequal" | Unmet _ -> "unmet"
  | Cycle -> "cycle" | Stuck _ -> "stuck" | Unanswered a -> "(unanswered " ^ datum_sexp a ^ ")" | GivenUp -> "given-up"
(* The explanation: the run that takes one step at a time, by the
   engine's names, to its end. There, for each block, the roots of its own
   explanation (`explanation_of`), each what it met and the places it
   rests on, and its error's candidates: the roots at the least place, a
   run of no place after every place, of which the order by structure
   takes one. Or the fault the run ends at. *)
and root_sexp (Conflict (w, from)) =
  "(" ^ met_sexp w ^ " (" ^ String.concat " " (List.map (function Some p -> string_of_int p.statement | None -> "-")
                                               (List.sort_uniq compare (places_of from))) ^ "))"
and explained_end () =
  let rec go s n = match steps language s with
    | [] -> Some s | s' :: _ -> if n >= !cap then None else go s' (n + 1) in
  go (start language Explaining !blocks []) 0
(* Block [b]'s error at the end [e] of the explanation: its roots at the
   least place, a run of no place after every place, each written. *)
and error_roots e b =
  (* a place before none, and places in the order of the text *)
  let least (Conflict (_, from)) =
    match List.filter_map Fun.id (places_of from) with
    | [] -> None
    | p :: ps -> Some (List.fold_left (fun m q -> if compare (q.statement, q.node, q.inside) (m.statement, m.node, m.inside) < 0 then q else m) p ps) in
  let before a b = match a, b with
    | Some p, Some q -> compare (p.statement, p.node, p.inside) (q.statement, q.node, q.inside)
    | Some _, None -> -1 | None, Some _ -> 1 | None, None -> 0 in
  match roots_of e b with
  | [] -> []
  | r :: rs ->
      let first = List.fold_left (fun m x -> if before (least x) m < 0 then least x else m) (least r) rs in
      List.sort compare (List.map root_sexp (List.filter (fun x -> before (least x) first = 0) (r :: rs)))
and explanation_sexp () =
  match explained_end () with
  | None -> [ "(explanation cut-short)" ]
  | Some e -> (match e.faulted with
      | Some f -> [ "(explanation " ^ fault_sexp f ^ ")" ]
      | None ->
          List.concat_map (fun b ->
              let line tag l = Printf.sprintf "(%s %d%s)" tag b (String.concat "" (List.map (fun r -> " " ^ r) l)) in
              let error = error_roots e b in
              line "explanation" (List.sort compare (List.map root_sexp (roots_of e b)))
              :: (if error = [] then [] else [ line "error" error ]))
            !blocks)

(* The counts, over the states a run reaches in every order: the states;
   the meetings asked (`meetings_of`), the runs of an equation, by group
   and pair, and the part holes made, by group, each told once over all
   the states; and the barriers' decisions, one for each state and each
   group whose decision is the barrier's. *)
type counts = { meetings : (((int list * value) * value) * bool, unit) Hashtbl.t; equations : (int list * int * int, unit) Hashtbl.t;
                parts : (int list * hole, unit) Hashtbl.t; mutable barriers : int }
let counting = { meetings = Hashtbl.create 64; equations = Hashtbl.create 64; parts = Hashtbl.create 64; barriers = 0 }
let count_state s =
  List.iter (fun m -> Hashtbl.replace counting.meetings m ()) (meetings_of language s);
  List.iter (fun t -> match equation_run t.stack with Some (a, b) -> Hashtbl.replace counting.equations (t.group_of, a, b) () | None -> ()) s.tasks;
  List.iter (fun g -> List.iter (function Part _ as x -> Hashtbl.replace counting.parts (g.gid, x) () | Described _ -> ()) g.made) s.groups;
  if s.faulted = None && fault_now language s = None && s.mode_of = Running then
    List.iter (fun g -> if g.gid <> [] && settled language s g.gid && own_step language s g.gid = None
                           && ready_barrier language s g.gid && barrier_step language s g.gid <> None
                        then counting.barriers <- counting.barriers + 1) s.groups
let modelling = Sys.getenv_opt "MODEL" = Some "1"
let () = if modelling then state_reached := count_state

let write_file path text =
  let rec make d = if not (Sys.file_exists d) then (make (Filename.dirname d); Sys.mkdir d 0o755) in
  make (Filename.dirname path);
  let oc = open_out_bin path in output_string oc text; close_out oc
let reference_folder () = Sys.getenv "REFERENCE"
(* The model of the program at [path] under `programs/`: its ending, what
   each block that answers left with, the explanation's roots, and the
   counts. *)
let write_model path final states =
  let lines =
    [ "; what Engine.v says of " ^ path ^ ", written by holes.sh (MODEL=1)" ]
    @ ending_sexp final
    @ List.sort compare !last_leaves
    @ explanation_sexp ()
    @ [ Printf.sprintf "(states %d)" states; Printf.sprintf "(meetings %d)" (Hashtbl.length counting.meetings);
        Printf.sprintf "(equations %d)" (Hashtbl.length counting.equations); Printf.sprintf "(parts %d)" (Hashtbl.length counting.parts);
        Printf.sprintf "(barriers %d)" counting.barriers ] in
  write_file (Filename.concat (Filename.concat (reference_folder ()) "model") (Filename.remove_extension path ^ ".model"))
    (String.concat "\n" lines ^ "\n")

(* ------------------------------------------------------------ random programs *)

(* Three holes, two or three producers beside each other, each telling
   one or two equations of atoms, List, Pair and the holes; the block reads
   the head of one hole. The verdict expected is an independent unifier's
   over all the equations at once: a clash or a cycle refuses, a hole left
   open is refused as stuck. *)
type spec = H of int | A of int | L of spec | P of spec * spec
let rec show_spec = function
  | H i -> "?" ^ String.make 1 (Char.chr (97 + i)) | A n -> if n = 3 then "Nat" else "Bool"
  | L s -> "List(" ^ show_spec s ^ ")" | P (a, b) -> "Pair(" ^ show_spec a ^ "," ^ show_spec b ^ ")"
let reference eqs target =
  let s = Hashtbl.create 8 in
  let rec walk = function H i -> (match Hashtbl.find_opt s i with Some v -> walk v | None -> H i) | v -> v in
  let rec occurs i v = match walk v with H j -> i = j | A _ -> false | L x -> occurs i x | P (a, b) -> occurs i a || occurs i b in
  let rec unify a b = match walk a, walk b with
    | H i, H j when i = j -> true
    | H i, v | v, H i -> not (occurs i v) && (Hashtbl.replace s i v; true)
    | A m, A n -> m = n
    | L x, L y -> unify x y
    | P (a, b), P (c, d) -> unify a c && unify b d
    | _ -> false in
  if not (List.for_all (fun (i, v) -> unify (H i) v) eqs) then Refuses
  else match walk (H target) with
    | H _ -> Refuses | A n -> Answers (atom n) | L _ -> Answers (atom list_) | P _ -> Answers (atom pair)
let rec spec_text = function
  | H i -> String.make 1 (Char.chr (97 + i)) | A n -> if n = 3 then "Nat" else "Bool"
  | L s -> "(List " ^ spec_text s ^ ")" | P (a, b) -> "(Pair " ^ spec_text a ^ " " ^ spec_text b ^ ")"
(* The [i]-th program drawn, as the text of a program, under
   `drawn/` of the model when the run writes it. *)
let random_program st i =
  let rec spec d = match Random.State.int st (if d = 0 then 2 else 4) with
    | 0 -> H (Random.State.int st 3) | 1 -> A (if Random.State.bool st then 3 else 4)
    | 2 -> L (spec (d - 1)) | _ -> P (spec (d - 1), spec (d - 1)) in
  let producer () = List.init (1 + Random.State.int st 2) (fun _ -> (Random.State.int st 3, spec 2)) in
  let producers = List.init (2 + Random.State.int st 2) (fun _ -> producer ()) in
  let target = Random.State.int st 3 in
  let codes = List.mapi (fun i _ -> 20 + i) producers in
  let name = Printf.sprintf "random: %s; read ?%c"
      (String.concat " | " (List.map (fun eqs -> String.concat ", " (List.map (fun (i, v) -> show_spec (H i) ^ " = " ^ show_spec v) eqs)) producers))
      (Char.chr (97 + target)) in
  let mark = match reference (List.concat producers) target with
    | Answers v -> "ANSWER " ^ value_sexp v | Refuses -> "REFUSED" | Faults -> "FAULT" | Undecided -> "UNDECIDED" in
  let rule c eqs = Printf.sprintf "(rule %d (a b c) %s)" c
      (List.fold_right (fun (i, v) k -> Printf.sprintf "(tell %s %s %s)" (spec_text (H i)) (spec_text v) k) eqs "(ret 0)") in
  let text = String.concat "\n"
      ([ "; " ^ name; ";~ " ^ mark;
         Printf.sprintf "(rule 10 _ (giving (a b c) (%s) (head %s h (ret h))))" (String.concat " " (List.map string_of_int codes)) (spec_text (H target)) ]
       @ List.map2 rule codes producers) ^ "\n" in
  let path = Printf.sprintf "drawn/%03d.program" i in
  if modelling then write_file (Filename.concat (Filename.concat (reference_folder ()) "model") path) text;
  let (_, rules, expected) = program_of_text "" text in
  (path, (name, rules, expected))

(* A program that gives the rule 11 runs a second block, whose question
   it is, and one that gives 12 a third; the verdict read is the first
   block's. *)
let blocks_of rs = if List.mem_assoc 12 rs then [ 0; 1; 2 ] else if List.mem_assoc 11 rs then [ 0; 1 ] else [ 0 ]
let check (path, (name, rs, expected)) =
  rules := rs;
  Hashtbl.reset counting.meetings; Hashtbl.reset counting.equations; Hashtbl.reset counting.parts; counting.barriers <- 0;
  program_name := name;
  States.reset well_formed_of;
  Hashtbl.reset informed;
  blocks := blocks_of rs;
  let s0 = start language Running !blocks [] in
  if checks_wanted then record "wf_start" (fun () -> if well_formed language s0 then Held else Broken) (shown "the start" s0);
  if Sys.getenv_opt "TRACE" <> None then trace s0;
  let ill_before = !ill_formed in
  let words = Gc.minor_words () in
  reached_states := [];
  let ends, cut, n, pairs, unmet, _ = explore s0 in
  if checks_wanted && !checking then run_ended ();
  if Sys.getenv_opt "PAIRS" <> None then check_alike_pairs ();
  if Sys.getenv_opt "COST" <> None then
    Printf.printf "%8.1f Mwords %6d states  %s\n" ((Gc.minor_words () -. words) /. 1e6) n name;
  total_states := !total_states + n; total_pairs := !total_pairs + pairs;
  if cut then incr cut_short;
  let alike = match ends with e :: rest -> List.for_all (( = ) e) rest | [] -> false in
  let verdict_ok (v, _) = match expected with
    | Answers x -> v = "answer " ^ content x
    | Refuses -> String.length v >= 7 && String.sub v 0 7 = "refused"
    | Faults -> String.length v > 5 && String.sub v 0 5 = "fault"
    | Undecided -> v = "undecided" in
  (* each ROOT mark is a root of block 0's error, as the explanation writes it *)
  let roots_ok = match Hashtbl.find_opt root_marks name with
    | None -> true
    | Some marks ->
        let error = match explained_end () with Some e when e.faulted = None -> error_roots e 0 | _ -> [] in
        let missing = List.filter (fun m -> not (List.mem m error)) marks in
        if missing <> [] then Printf.printf "  block 0's error is %s, where its marks ask %s\n"
            (if error = [] then "none" else String.concat " " error) (String.concat " " missing);
        missing = [] in
  let ok = alike && ends <> [] && List.for_all verdict_ok ends && unmet = 0 && not cut && !ill_formed = ill_before && roots_ok in
  (* every program, named and drawn, is run again explaining; inside the
     explaining run only the named ones are checked step by step *)
  if checks_wanted && Sys.getenv_opt "EXPLAIN" <> Some "0" && not cut then measured "(the explaining runs)" (fun () -> explain ends);
  if not ok then incr failures;
  (match !last_end with Some e when ok && modelling -> write_model path e n | _ -> ());
  let show = Sys.getenv_opt "SHOW" <> None in
  if not ok || show then begin
    Printf.printf "%s %s\n  %d states, %d branching, %d reach two ends%s\n" (if ok then "ok  " else "FAIL") name n pairs unmet (if cut then ", cut short" else "");
    List.iter (fun (v, cs) -> Printf.printf "  %s%s\n" v (if cs = [] then "" else "; " ^ String.concat ", " cs)) ends
  end

(* The gate of the set: each statement of the table "The set and its
   checks" of ../NECESSARY.md is tested by the checks its row names, each
   of which met its premises somewhere, or its row says `none:` and why.
   A whole run that finds a statement with no check fails. *)
let check_the_set () =
  let here = Filename.dirname Sys.executable_name in
  let file = try Sys.getenv "NECESSARY" with Not_found -> Filename.concat here "NECESSARY.md" in
  let lines =
    let ic = open_in file in
    let rec go acc = match input_line ic with l -> go (l :: acc) | exception End_of_file -> close_in ic; List.rev acc in
    go [] in
  let rec after = function [] -> [] | l :: rest -> if l = "## The set and its checks" then rest else after rest in
  let names cell =
    let parts = String.split_on_char '`' cell in
    List.filteri (fun i _ -> i mod 2 = 1) parts in
  let rows = List.filter_map (fun l ->
      match String.split_on_char '|' l with
      | [ ""; stmt; _; checks; "" ] when String.length (String.trim stmt) > 0 && (String.trim stmt).[0] = '`' ->
          Some (List.hd (names stmt), String.trim checks)
      | _ -> None) (after lines) in
  let unchecked = List.filter_map (fun (stmt, cell) ->
      if String.length cell >= 5 && String.sub cell 0 5 = "none:" then None
      else
        let missing = List.filter (fun n -> match Hashtbl.find_opt tallies n with Some t -> t.met = 0 | None -> true) (names cell) in
        if names cell = [] || missing <> [] then Some (stmt, missing) else None) rows in
  Printf.printf "the set: %d statements, %d with no check\n" (List.length rows) (List.length unchecked);
  List.iter (fun (stmt, missing) ->
      Printf.printf "UNCHECKED %s: %s\n" stmt (if missing = [] then "no check named" else "no check met its premises: " ^ String.concat ", " missing))
    unchecked;
  if rows = [] || unchecked <> [] then exit 1

