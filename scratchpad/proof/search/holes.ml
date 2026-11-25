(* The programs of the holes, run on Engine.v in every order.

   Engine.v is extracted to OCaml (`EngineExtract.v`) and given a small
   language: values are terms of heads over parts, holes, and three
   values no head takes apart. Each program is a block's question and the
   rules it asks and posts; it is run from the start in every order of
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
   whose name starts with it; `SHOW=1` prints every ending; `EVERY=1`
   names the program of every failure of a statement; `EXPLAIN=0` leaves
   the explaining runs out; `CHECKS=0` runs no statement; `COST=1` prints
   the work of each program; `CAP` bounds
   the states of a program; `DRAWS` and `SEED` choose the random part. *)
open Engine

(* ------------------------------------------------------------ values *)

(* A value is a number for a term: an atom (a head with no parts; the
   small ones are numbers too), a head over parts, a hole, and ten that
   no head takes apart: [next(n)], which computes to n + 1, so the
   language's equation takes it as one with that number; [thr(...)],
   whose equation goes through a hole it makes; [loop(k)], which the
   equation takes as one with 24(loop(k)), a stream with no hole in it;
   [sel(?y)], whose head waits on ?y: Nat where ?y is Bool, else Bool;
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
let sel y = match term y with Atom 4 -> nat | Atom _ | Node _ -> bool | _ -> intern (Sel y)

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
(* How deep a value goes: one more than its deepest part. *)
let rec depth v = match term v with
  | Node (_, ps) -> 1 + List.fold_left (fun m p -> max m (depth p)) 0 ps
  | _ -> 0

(* The atoms 20 and 21 are one number to the equation: a class may hold
   both heads, as `Natural` beside `Offset` does. *)
let rec number v = match term v with
  | Atom 21 -> Some 20 | Atom n -> Some n
  | Next x -> Option.map (fun n -> n + 1) (number x)
  | _ -> None

(* 23() and 23(v) are one value to the equation where v is one with 5:
   a class may hold the head 23 at two numbers of parts. *)
let one_part_of_23 a b = match term a, term b with
  | Atom 23, Node (23, [ w ]) | Node (23, [ w ]), Atom 23 -> Some w
  | _ -> None

(* The language's equation of two values the tell does not take apart:
   23() and 23(v) as v and 5, two numbers by their number, a hole told the other
   side, [sel] once its hole has a head, two [thr] through a hole it
   makes and every part told that hole, two [checked] once question 71
   answers 0, [loop(k)] and 24(v) where it is
   one with v, two values of one head part by part; else refused. *)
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
    | (a, b) :: rest when one_part_of_23 a b <> None ->
        (match one_part_of_23 a b with Some w -> go ((w, atom 5) :: rest) | None -> go rest)
    | (a, b) :: rest when number a <> None && number b <> None ->
        if number a = number b then go rest else Ret (Refused (atom 1))
    | (a, b) :: rest when is_hole_v a -> Tell (as_hole a, b, go rest)
    | (a, b) :: rest when is_hole_v b -> Tell (as_hole b, a, go rest)
    | (a, b) :: rest -> (match term a, term b with
        | Thr xs, Thr ys when List.length xs = List.length ys ->
            MakeHole (datum 900 [ a; b ], fun n -> go (List.map (fun x -> (x, hv n)) (xs @ ys) @ rest))
        | Node (h, xs), Node (k, ys) when h = k && List.length xs = List.length ys -> go (List.combine xs ys @ rest)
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
   themselves, from 0; 30 and 50 to 57 choices of stage 1, 58 and 59 of
   stage 2, 52 and 53 tried to the end of their frame; 60 to 69 actions
   that propagate; every other code a question. *)
let is_action c = c = 30 || (c >= 50 && c < 70)
let stage_of c = if c = 30 || (c >= 50 && c < 58) then 1 else if c = 58 || c = 59 then 2 else 0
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
  shape_of; depth; rebuild; of_hole = hv;
  join = fact_join;
  is_final = fact_final; whole = (fun f -> if f mod 10 >= 8 then Some (atom 0) else None); owner = (fun f -> f / 10);
  rule = rule_of;
  answer_join = (fun _ a b -> Some (max a b));
  assumption = (fun q -> let (c, _) = undatum q in if c = 25 || c = 26 || (c >= 40 && c < 50) then Some (atom 0) else None);
  block_question = (fun b -> datum (10 + b) []);
  perform = rule_of;
  stage = (fun a -> stage_of (fst (undatum a)));
  place_of_action = (fun a -> Some { statement = fst (undatum a); node = 0; inside = 0 });
  (* questions 80 to 89 stand at their code, as a question about a node of
     the source does; every other question at no place *)
  place_of_question = (fun q -> let c = fst (undatum q) in
                         if c >= 80 && c < 90 then Some { statement = c; node = 0; inside = 0 } else None);
  holds_to_end = (fun a -> let c = fst (undatum a) in c = 52 || c = 53);
  equation; value_before = before; action_before;
}

(* ------------------------------------------------------------ the rules' words *)

let retn n = Ret (Ok (atom n))
let ret v = Ret (Ok v)
let refuse n = Ret (Refused (atom n))
let tell a v k = Tell (as_hole a, v, k)
(* A hole's head, as an atom; a value no head takes apart, as it is. *)
let head_value v = match term v with Node (h, _) -> atom h | _ -> v
let head a k = HeadOf (as_hole a, fun v -> k (head_value v))
(* The parts of a hole's imitation. *)
let parts_of a k = HeadOf (as_hole a, fun v -> k (match term v with Node (_, ps) -> ps | _ -> []))
let rec head_at a path k = match path with
  | [] -> head a k
  | i :: rest -> parts_of a (fun ps -> if i < List.length ps then head_at (List.nth ps i) rest k else refuse 8)
let same a b yes no = if a = b then yes else no
(* An attempt: [ok] of its answer, [no] of its refusal, the engine's
   (`TakenBack`) as 0. *)
let attempt body ok no = Attempt (body, function Ok v -> ok v | Refused d -> no d | TakenBack -> no (atom 0))
let or_99 body = attempt body ret (fun _ -> retn 99)
(* A block's try: the block's question opens it as its first step and
   answers what it comes to. *)
let try_ body = Attempt (body, fun r -> Ret r)
(* [n] holes a maker at [site] describes, with [args]. *)
let holes site args n k =
  let rec go i acc = if i = n then k (List.rev acc) else MakeHole (datum site (args @ [ atom i ]), fun x -> go (i + 1) (hv x :: acc)) in
  go 0 []
(* The hole description [k] of [xs] names. *)
let made k xs body = MakeHole (datum (100 + k) xs, fun x -> body (hv x))
let made_decided xs body = MakeDecided (datum 103 xs, body)
let dv d = hv (decided_hole d)
let decide d v k = Decide (d, v, k)
let settled_at a k = SettledValue (as_hole a, function Some v -> k v | None -> refuse 0)
let settled_or a k open_ = SettledValue (as_hole a, function Some v -> k v | None -> open_)
(* A check of a question, or a post of an action or a choice. *)
let check c args k = if is_action c then Post (datum c args, k) else Require (datum c args, atom 0, k)
let checks cs args k = List.fold_right (fun c k -> check c args k) cs k
let giving n cs last = holes 0 [] n (fun hs -> checks cs hs (last hs))
(* A question asked: its answer read, a refusal given on, the engine's as
   the engine's. *)
let asks q args k = Ask (datum q args, function Ok v -> k v | Refused _ -> refuse 0 | TakenBack -> Ret TakenBack)
let ruled q args k no = Ask (datum q args, function Ok v -> k v | r -> no r)
let round q args first again = ruled q args (fun r -> same r (atom 0) first (again r)) (fun r -> Ret r)
(* A fact told, read at least a value, read final, read whole. *)
let tell_fact f v k = TellFact (f, v, k)
let at_least f v k = AtLeast (f, v, k)
let final_value f k = FinalValue (f, k)
let whole_value f k = WholeValue (f, k)
(* A wait nothing ends. *)
let never = holes 9999 [] 1 (fun zs -> head (List.hd zs) (fun _ -> retn 0))
let arg args i = try List.nth args i with _ -> atom 0
let on f args = f (arg args 0) (arg args 1) (arg args 2)
let four f args = f (arg args 0) (arg args 1) (arg args 2) (arg args 3)
let eq f = on (fun a b c -> f a b c (retn 0))
(* A default of a choice: the hole told [v] in an attempt, which gives
   it up where it does not fit. *)
let default pick v = on (fun a b c -> attempt (tell (pick a b c) v (retn 0)) (fun _ -> retn 0) (fun _ -> retn 0))

type expect = Answers of int | AnswersV of int | Refuses | Faults | Undecided

(* ------------------------------------------------------------ the programs *)

let programs : (string * (int * (int list -> prog)) list * expect) list =
  let fixed p = fun (_ : int list) -> p in
  let member site q = fixed (attempt (holes site [] 1 (fun ps -> check q ps (head (List.hd ps) (fun _ -> retn 0))))
                               (fun _ -> retn 0) (fun _ -> retn 1)) in
  let n3 = next (atom 3) and four_ = atom 4 in
  [
  "T1. a trial of a later stage decides ?a, made in its frame, and nothing else does",
  [ (10, fixed (giving 1 [ 24; 30 ] (fun _ -> retn 5)));
    (24, on (fun a _ _ -> head a (fun h -> same h nat (retn 0) (refuse 3))));
    (30, on (fun a _ _ -> attempt (tell a nat (retn 0)) (fun _ -> retn 0) (fun _ -> retn 0)))], Answers 5;
  "T2. a search of two candidates: ?a = Bool is refused by a check of the frame, ?a = Nat is kept",
  [ (10, fixed (giving 1 [ 24; 30 ] (fun _ -> retn 5)));
    (24, on (fun a _ _ -> head a (fun h -> same h nat (retn 0) (refuse 3))));
    (30, on (fun a _ _ -> attempt (tell a bool (retn 0)) (fun _ -> retn 0)
               (fun _ -> attempt (tell a nat (retn 0)) (fun _ -> retn 0) (fun _ -> retn 0))))], Answers 5;
  "A1. an action posted twice in one group runs once there: ?a = List(Nat)",
  [ (10, fixed (giving 1 [ 60; 60 ] (fun hs -> head (List.hd hs) ret)));
    (60, eq (fun a _ _ -> tell a (lst nat)))], Answers list_;
  "A2. an action posted in the frame runs no more in an attempt inside it",
  [ (10, fixed (giving 1 [ 60 ] (fun hs -> or_99 (check 60 hs (head (List.hd hs) ret)))));
    (60, eq (fun a _ _ -> tell a (lst nat)))], Answers list_;
  "A3. an action posted in an attempt that fails is posted again in the frame",
  [ (10, fixed (giving 1 [] (fun hs ->
       attempt (check 60 hs (tell (List.hd hs) nat (retn 0))) (fun _ -> retn 1) (fun _ -> check 60 hs (head (List.hd hs) ret)))));
    (60, eq (fun a _ _ -> tell a (lst nat)))], Answers list_;
  "A4. the frame's action waits on ?b; an attempt binds ?b and posts it again, then the frame binds ?b",
  [ (10, fixed (giving 2 [ 61 ] (fun hs -> let a = List.nth hs 0 and b = List.nth hs 1 in
       let after = tell b nat (head a ret) in
       attempt (tell b nat (tell a (lst bool) (check 61 hs (retn 0)))) (fun _ -> after) (fun _ -> after))));
    (61, on (fun a b _ -> head b (fun h -> tell a (lst h) (retn 0))))], Answers list_;
  "A5. an action posted in an attempt, then in its frame while the attempt lives, runs in both; its hole is one, by its description",
  [ (10, fixed (giving 3 [ 24; 25 ] (fun hs -> let b = List.nth hs 1 and c = List.nth hs 2 in
       attempt (check 60 hs (tell b nat (head c (fun _ -> retn 0)))) (fun _ -> retn 1) (fun _ -> retn 2))));
    (24, fun args -> on (fun _ b c -> head b (fun _ -> check 60 args (tell c nat (retn 0)))) args);
    (25, eq (fun _ b _ -> tell b nat));
    (60, on (fun a _ _ -> holes 600 [ a ] 1 (fun hs -> tell a (lst (List.hd hs)) (retn 0))))], Answers 1;
  "A6. two actions posted in one group, each opening an attempt and asking a question that asks itself: each run opens its groups under a name of its own",
  [ (10, fixed (giving 1 [ 60; 61 ] (fun hs -> head (List.hd hs) ret)));
    (60, on (fun a _ _ -> tell a nat (attempt (retn 0) (fun _ -> asks 40 [] (fun _ -> retn 0)) (fun _ -> retn 0))));
    (61, on (fun a _ _ -> tell a nat (attempt (retn 0) (fun _ -> asks 40 [] (fun _ -> retn 0)) (fun _ -> retn 0))));
    (40, fixed (asks 41 [] (fun k -> same k (atom 0) (retn 1) (retn 1))));
    (41, fixed (asks 40 [] (fun c -> same c (atom 0) (retn 0) (retn 1))))], Answers 3;
  "A7. an action posted in an attempt, then in its frame, reads a hole only the attempt has told: the attempt waits on its run",
  [ (10, fixed (giving 2 [ 24; 25 ] (fun hs ->
       attempt (holes 700 [] 1 (fun zs -> tell (List.hd zs) nat (check 60 hs (retn 0)))) (fun _ -> retn 1) (fun _ -> retn 2))));
    (24, fun args -> on (fun _ b _ -> head b (fun _ -> check 60 args (retn 0))) args);
    (25, eq (fun _ b _ -> tell b nat));
    (60, on (fun a _ _ -> holes 700 [] 1 (fun zs -> head (List.hd zs) (fun _ -> tell a (lst nat) (retn 0)))))], Refuses;
  "E1. two equations of one group, each through a hole it makes: thr(?x,Nat) = thr(Nat,?x) and thr(?u,Bool) = thr(Bool,?u): ?x = Nat",
  [ (10, fixed (giving 4 [ 20; 21 ] (fun hs -> head (List.nth hs 2) ret)));
    (20, four (fun a _ x _ -> tell a (thr [ x; nat ]) (tell a (thr [ nat; x ]) (retn 0))));
    (21, four (fun _ b _ u -> tell b (thr [ u; bool ]) (tell b (thr [ bool; u ]) (retn 0))))], Answers 3;
  "E2. an equation through a hole it makes, in an attempt and again in its frame while the attempt lives",
  [ (10, fixed (giving 2 [ 24 ] (fun hs -> let a = List.nth hs 0 and x = List.nth hs 1 in
       attempt (tell a (thr [ x; nat ]) (tell a (thr [ nat; x ]) (retn 0))) (fun _ -> head x ret) (fun _ -> retn 99))));
    (24, on (fun a x _ -> tell a (thr [ x; nat ]) (tell a (thr [ nat; x ]) (retn 0))))], Answers 3;
  "AS1. F1 beside an equation through a hole it makes: the steps of TellFact taken from states alike",
  [ (10, fixed (try_ (giving 0 [ 29; 20; 21 ] (fun _ -> at_least 0 (atom 2) (retn 2)))));
    (20, fixed (tell_fact 0 (atom 1) (retn 0))); (21, fixed (tell_fact 0 (atom 2) (retn 0)));
    (29, fixed (holes 800 [] 2 (fun zs -> let a = List.nth zs 0 and x = List.nth zs 1 in
       tell a (thr [ x; nat ]) (tell a (thr [ nat; x ]) (retn 0))))) ], Answers 2;
  "AS2. D1 beside an equation through a hole it makes: the steps of MakeDecided and Decide taken from states alike",
  [ (10, fixed (giving 1 [ 29; 20 ] (fun hs -> made_decided [ List.hd hs ] (fun d -> head (dv d) ret))));
    (20, on (fun a _ _ -> made_decided [ a ] (fun d -> decide d nat (retn 0))));
    (29, fixed (holes 800 [] 2 (fun zs -> let a = List.nth zs 0 and x = List.nth zs 1 in
       tell a (thr [ x; nat ]) (tell a (thr [ nat; x ]) (retn 0))))) ], Answers 3;
  "AS3. A2 beside an equation through a hole it makes: the steps of Post and Attempt taken from states alike",
  [ (10, fixed (giving 1 [ 29; 60 ] (fun hs -> or_99 (check 60 hs (head (List.hd hs) ret)))));
    (60, eq (fun a _ _ -> tell a (lst nat)));
    (29, fixed (holes 800 [] 2 (fun zs -> let a = List.nth zs 0 and x = List.nth zs 1 in
       tell a (thr [ x; nat ]) (tell a (thr [ nat; x ]) (retn 0))))) ], Answers list_;
  "AS4. an attempt makes ?c, ?e, ?f and ?d, tells ?c = ?a, ?c = List(?b), ?e = ?b, ?e = List(Nat), ?f = ?u and ?f = List(?b) beside the block's ?a = List(?b), ?b = List(Nat) and ?u = List(?b), each by a check of its own, and waits on ?d, which a default of a later stage decides: the barrier's steps taken from states alike, the attempt's layer holding one equation or two of each",
  [ (10, fixed (giving 3 [ 20; 21; 22 ] (fun hs -> let a = List.nth hs 0 and b = List.nth hs 1 and u = List.nth hs 2 in
       or_99 (holes 801 [] 4 (fun cs -> let c = List.nth cs 0 and e = List.nth cs 1 and f = List.nth cs 2 and d = List.nth cs 3 in
         tell c a (tell c (lst b) (tell e b (tell e (lst nat) (tell f u (tell f (lst b) (check 50 [ d ] (head d ret))))))))))));
    (20, eq (fun a b _ -> tell a (lst b)));
    (21, eq (fun _ b _ -> tell b (lst nat)));
    (22, eq (fun _ b u -> tell u (lst b)));
    (50, default (fun a _ _ -> a) nat)], Answers 3;
  "AS5. TH1 beside an equation through a hole it makes: the fault TwoHeads taken from states alike",
  [ (10, fixed (giving 1 [ 29; 20; 21 ] (fun hs -> head (List.hd hs) ret)));
    (20, eq (fun a _ _ -> tell a (atom 20))); (21, eq (fun a _ _ -> tell a (atom 21)));
    (29, fixed (holes 800 [] 2 (fun zs -> let a = List.nth zs 0 and x = List.nth zs 1 in
       tell a (thr [ x; nat ]) (tell a (thr [ nat; x ]) (retn 0))))) ], Faults;
  "AS6. F7 beside an equation through a hole it makes: the fault FedBack taken from states alike",
  [ (10, fixed (try_ (giving 0 [ 29; 20 ] (fun _ -> whole_value 8 (fun v -> tell_fact 8 (atom 3) (ret v))))));
    (20, fixed (tell_fact 8 (atom 1) (retn 0)));
    (29, fixed (holes 800 [] 2 (fun zs -> let a = List.nth zs 0 and x = List.nth zs 1 in
       tell a (thr [ x; nat ]) (tell a (thr [ nat; x ]) (retn 0))))) ], Faults;
  "AS7. F2 beside an equation through a hole it makes: the steps of FinalValue taken from states alike",
  [ (10, fixed (try_ (giving 0 [ 29; 20 ] (fun _ -> final_value 0 ret))));
    (20, fixed (tell_fact 0 (atom 9) (retn 0)));
    (29, fixed (holes 800 [] 2 (fun zs -> let a = List.nth zs 0 and x = List.nth zs 1 in
       tell a (thr [ x; nat ]) (tell a (thr [ nat; x ]) (retn 0))))) ], Answers 9;
  "AS8. a decided hole decided Nat and read by its decision, beside an equation through a hole it makes: the steps of Bound taken from states alike",
  [ (10, fixed (giving 1 [ 29; 20 ] (fun hs -> made_decided [ List.hd hs ] (fun d -> Bound (d, ret)))));
    (20, on (fun a _ _ -> made_decided [ a ] (fun d -> decide d nat (retn 0))));
    (29, fixed (holes 800 [] 2 (fun zs -> let a = List.nth zs 0 and x = List.nth zs 1 in
       tell a (thr [ x; nat ]) (tell a (thr [ nat; x ]) (retn 0))))) ], Answers 3;
  "M1. two rules make the element of ?a: one tells ?a = List(?e), the other ?e = Nat",
  [ (10, fixed (giving 1 [ 20; 21 ] (fun hs -> made 0 [ List.hd hs ] (fun e -> head e ret))));
    (20, on (fun a _ _ -> made 0 [ a ] (fun e -> tell a (lst e) (retn 0))));
    (21, on (fun a _ _ -> made 0 [ a ] (fun e -> tell e nat (retn 0))))], Answers 3;
  "M2. a trial makes the hole its frame made, by the same description, and decides it",
  [ (10, fixed (giving 1 [ 30 ] (fun hs -> made 0 [ List.hd hs ] (fun e -> head e ret))));
    (30, on (fun a _ _ -> attempt (made 0 [ a ] (fun e -> tell e nat (retn 0))) (fun _ -> retn 0) (fun _ -> retn 0)))], Answers 3;
  "M3. a candidate that made the hole and told it Bool is refused by a check of the frame; the next makes it again and tells Nat",
  [ (10, fixed (giving 1 [ 24; 30 ] (fun hs -> made 0 [ List.hd hs ] (fun e -> head e ret))));
    (24, on (fun a _ _ -> made 0 [ a ] (fun e -> head e (fun h -> same h nat (retn 0) (refuse 3)))));
    (30, on (fun a _ _ -> attempt (made 0 [ a ] (fun e -> tell e bool (retn 0))) (fun _ -> retn 0)
               (fun _ -> attempt (made 0 [ a ] (fun e -> tell e nat (retn 0))) (fun _ -> retn 0) (fun _ -> retn 0))))], Answers 3;
  "M4. an attempt makes the hole and tells it Nat while a check of its frame made it and waits on its head",
  [ (10, fixed (giving 1 [ 24 ] (fun hs -> let a = List.hd hs in
       attempt (made 0 [ a ] (fun e -> tell e nat (retn 0))) (fun _ -> made 0 [ a ] (fun e -> head e ret)) (fun _ -> retn 99))));
    (24, on (fun a _ _ -> made 0 [ a ] (fun e -> head e (fun _ -> retn 0))))], Answers 3;
  "M5. two attempts beside each other make the hole and tell it Nat",
  [ (10, fixed (giving 1 [ 20; 21 ] (fun hs -> made 0 [ List.hd hs ] (fun e -> head e ret))));
    (20, on (fun a _ _ -> attempt (made 0 [ a ] (fun e -> tell e nat (retn 0))) (fun _ -> retn 0) (fun _ -> retn 1)));
    (21, on (fun a _ _ -> attempt (made 0 [ a ] (fun e -> tell e nat (retn 0))) (fun _ -> retn 0) (fun _ -> retn 1)))], Answers 3;
  "M6. two attempts beside each other make the hole and tell it Nat and Bool: the fault OneHoleTwoUnknowns in every order",
  [ (10, fixed (giving 1 [ 20; 21 ] (fun hs -> made 0 [ List.hd hs ] (fun e -> head e ret))));
    (20, on (fun a _ _ -> attempt (made 0 [ a ] (fun e -> tell e nat (retn 0))) (fun _ -> retn 0) (fun _ -> retn 1)));
    (21, on (fun a _ _ -> attempt (made 0 [ a ] (fun e -> tell e bool (retn 0))) (fun _ -> retn 0) (fun _ -> retn 1)))], Faults;
  "M6b. the same with List(Nat) and List(Bool): the conflict is below the head, the fault the same",
  [ (10, fixed (giving 1 [ 20; 21 ] (fun hs -> made 0 [ List.hd hs ] (fun e -> head e ret))));
    (20, on (fun a _ _ -> attempt (made 0 [ a ] (fun e -> tell e (lst nat) (retn 0))) (fun _ -> retn 0) (fun _ -> retn 1)));
    (21, on (fun a _ _ -> attempt (made 0 [ a ] (fun e -> tell e (lst bool) (retn 0))) (fun _ -> retn 0) (fun _ -> retn 1)))], Faults;
  "M6c. the same, the frame made the hole too: two makers side by side each made and told it, the fault, whenever the frame made it",
  [ (10, fixed (giving 1 [ 20; 21 ] (fun hs -> made 0 [ List.hd hs ] (fun e -> head e ret))));
    (20, on (fun a _ _ -> made 0 [ a ] (fun _ -> attempt (made 0 [ a ] (fun e -> tell e nat (retn 0))) (fun _ -> retn 0) (fun _ -> refuse 1))));
    (21, on (fun a _ _ -> made 0 [ a ] (fun _ -> attempt (made 0 [ a ] (fun e -> tell e bool (retn 0))) (fun _ -> retn 0) (fun _ -> refuse 1))))], Faults;
  "M7. two descriptions of one value make two holes: ?e = Nat and ?f = Bool",
  [ (10, fixed (giving 1 [ 20 ] (fun hs -> made 1 [ List.hd hs ] (fun f -> head f ret))));
    (20, on (fun a _ _ -> made 0 [ a ] (fun e -> made 1 [ a ] (fun f -> tell e nat (tell f bool (retn 0))))))], Answers 4;
  "D1. a decided hole bound to Nat by its rule, read by another rule",
  [ (10, fixed (giving 1 [ 20 ] (fun hs -> made_decided [ List.hd hs ] (fun d -> head (dv d) ret))));
    (20, on (fun a _ _ -> made_decided [ a ] (fun d -> decide d nat (retn 0))))], Answers 3;
  "D2. two rules bind a decided hole to Nat and Bool in one group: a conflict of the group, refused",
  [ (10, fixed (giving 1 [ 20; 21 ] (fun hs -> made_decided [ List.hd hs ] (fun d -> head (dv d) ret))));
    (20, on (fun a _ _ -> made_decided [ a ] (fun d -> decide d nat (retn 0))));
    (21, on (fun a _ _ -> made_decided [ a ] (fun d -> decide d bool (retn 0))))], Refuses;
  "D2L. the same, to List(Nat) and List(Bool): refused",
  [ (10, fixed (giving 1 [ 20; 21 ] (fun hs -> made_decided [ List.hd hs ] (fun d -> head (dv d) ret))));
    (20, on (fun a _ _ -> made_decided [ a ] (fun d -> decide d (lst nat) (retn 0))));
    (21, on (fun a _ _ -> made_decided [ a ] (fun d -> decide d (lst bool) (retn 0))))], Refuses;
  "D2La. the same inside an attempt: the attempt fails, 99",
  [ (10, fixed (giving 1 [] (fun hs -> or_99 (checks [ 20; 21 ] hs (made_decided [ List.hd hs ] (fun d -> head (dv d) ret))))));
    (20, on (fun a _ _ -> made_decided [ a ] (fun d -> decide d (lst nat) (retn 0))));
    (21, on (fun a _ _ -> made_decided [ a ] (fun d -> decide d (lst bool) (retn 0))))], Answers 99;
  "HM1. an attempt holds List(List(?r)) in a class whose values in its frame are wrap(List(List(Nat))), named twice on the frame's line; List(List(?s)) told into the class in the frame meets ?r's head inside in every order; the frame tells ?s, which the block never entails: refused as stuck, 99",
  [ (10, fixed (giving 4 [ 60 ] (fun hs -> or_99 (check 61 hs (or_99 (holes 600 [] 1 (fun rs ->
         let a = List.hd hs in tell a (wrap (lst (lst nat))) (tell a (lst (lst (List.hd rs))) (retn 0)))))))));
    (60, four (fun _ p b s -> tell p (wrap (lst (lst nat))) (tell b (lst (lst s)) (retn 0))));
    (61, four (fun a p b _ -> tell p (wrap (lst (lst nat))) (tell a p (tell a b (retn 0)))))], Answers 99;
  "TB1. the block posts 60, which tells ?b = wrap(List(List(Nat))) and ?b = List(List(?q)), and opens a frame that tells ?x = ?b and holds List(List(?r)) for ?x in an attempt inside; the frame's choice refuses, so its trial is given back: 99",
  [ (10, fixed (giving 3 [ 60 ] (fun hs -> let x = List.nth hs 0 and b = List.nth hs 1 in
         or_99 (check 50 hs (tell x b (or_99 (holes 600 [] 1 (fun rs -> tell x (lst (lst (List.hd rs))) never))))))));
    (60, on (fun _ b q -> tell b (wrap (lst (lst nat))) (tell b (lst (lst q)) (retn 0))));
    (50, fixed (refuse 3))], Answers 99;
  "TB2. the same inside the block's try, 60 posted in the try beside the frame: 99",
  [ (10, fixed (try_ (giving 3 [ 60 ] (fun hs -> let x = List.nth hs 0 and b = List.nth hs 1 in
         or_99 (check 50 hs (tell x b (or_99 (holes 600 [] 1 (fun rs -> tell x (lst (lst (List.hd rs))) never)))))))));
    (60, on (fun _ b q -> tell b (wrap (lst (lst nat))) (tell b (lst (lst q)) (retn 0))));
    (50, fixed (refuse 3))], Answers 99;
  "D3. ?b told the decided hole, then List(Nat); the hole's rule decides it Nat: one class holds Nat and List(Nat), refused",
  [ (10, fixed (giving 2 [ 20; 21 ] (fun hs -> made_decided [ List.hd hs ] (fun d -> head (dv d) ret))));
    (20, on (fun a _ _ -> made_decided [ a ] (fun d -> decide d nat (retn 0))));
    (21, on (fun a b _ -> made_decided [ a ] (fun d -> tell b (dv d) (tell b (lst nat) (retn 0)))))], Refuses;
  "D4. a decided hole made and bound by one action posted in an attempt and again in its frame",
  [ (10, fixed (giving 1 [] (fun hs -> attempt (check 62 hs (retn 0))
       (fun _ -> check 62 hs (made_decided [ List.hd hs ] (fun d -> head (dv d) ret))) (fun _ -> retn 99))));
    (62, on (fun a _ _ -> made_decided [ a ] (fun d -> decide d nat (retn 0))))], Answers 3;
  "D9. a decided hole made in the frame, decided Bool in an attempt and Nat beside it: the attempt fails",
  [ (10, fixed (giving 1 [ 20 ] (fun hs -> made_decided [ List.hd hs ] (fun d ->
       attempt (decide d bool (retn 0)) (fun _ -> head (dv d) ret) (fun _ -> retn 99)))));
    (20, on (fun a _ _ -> made_decided [ a ] (fun d -> decide d nat (retn 0))))], Answers 99;
  "D9b. the same, the frame deciding once a barrier answers a settled read of an open hole",
  [ (10, fixed (giving 2 [ 20 ] (fun hs -> made_decided [ List.hd hs ] (fun d ->
       attempt (decide d bool (retn 0)) (fun _ -> head (dv d) ret) (fun _ -> retn 99)))));
    (20, on (fun a b _ -> settled_or b (fun _ -> retn 0) (made_decided [ a ] (fun d -> decide d nat (retn 0)))))], Answers 99;
  "D9c. the frame tells the decided hole Bool; an attempt decides it Bool and is kept; the frame then decides Nat: refused",
  [ (10, fixed (giving 1 [] (fun hs -> made_decided [ List.hd hs ] (fun d -> tell (dv d) bool (
       attempt (decide d bool (retn 0)) (fun _ -> decide d nat (head (dv d) ret)) (fun _ -> retn 99))))))], Refuses;
  "D9d. the same, the frame deciding Nat once a barrier answers a settled read, kept or not by then: refused",
  [ (10, fixed (giving 2 [ 20 ] (fun hs -> made_decided [ List.hd hs ] (fun d -> tell (dv d) bool (
       attempt (decide d bool (retn 0)) (fun _ -> head (dv d) ret) (fun _ -> retn 99))))));
    (20, on (fun a b _ -> settled_or b (fun _ -> retn 0) (made_decided [ a ] (fun d -> decide d nat (retn 0)))))], Refuses;
  "L1. a value 300 deep told beside two holes told one, in either order: the tell steps, by the value's own depth",
  [ (10, fixed (giving 3 [ 20 ] (fun hs -> let a = List.nth hs 0 in
       tell a (List.fold_left (fun v _ -> lst v) nat (List.init 300 Fun.id)) (head a ret))));
    (20, eq (fun _ b c -> tell b c))], Answers 7;
  "D5. a decided hole bound to next(3) and to 4: two decisions in one group, refused",
  [ (10, fixed (giving 1 [ 20; 21 ] (fun hs -> made_decided [ List.hd hs ] (fun d -> head (dv d) ret))));
    (20, on (fun a _ _ -> made_decided [ a ] (fun d -> decide d n3 (retn 0))));
    (21, on (fun a _ _ -> made_decided [ a ] (fun d -> decide d four_ (retn 0))))], Refuses;
  "D6. two rules bind a decided hole to Nat alike: one binding",
  [ (10, fixed (giving 1 [ 20; 21 ] (fun hs -> made_decided [ List.hd hs ] (fun d -> head (dv d) ret))));
    (20, on (fun a _ _ -> made_decided [ a ] (fun d -> decide d nat (retn 0))));
    (21, on (fun a _ _ -> made_decided [ a ] (fun d -> decide d nat (retn 0))))], Answers 3;
  "D7. a decided hole bound to ?b, which two rules tell next(3) and 4: settled at 4, the class's head",
  [ (10, fixed (giving 2 [ 20; 21; 22 ] (fun hs -> made_decided [ List.hd hs ] (fun d -> settled_at (dv d) (fun r -> same r four_ (retn 1) (retn 2))))));
    (20, on (fun a b _ -> made_decided [ a ] (fun d -> decide d b (retn 0))));
    (21, on (fun _ b _ -> tell b n3 (retn 0)));
    (22, on (fun _ b _ -> tell b four_ (retn 0)))], Answers 1;
  "D8. a rule tells a decided hole the value its rule decides: an equation of its class as any, Nat",
  [ (10, fixed (giving 1 [ 20; 21 ] (fun hs -> made_decided [ List.hd hs ] (fun d -> head (dv d) ret))));
    (20, on (fun a _ _ -> made_decided [ a ] (fun d -> decide d nat (retn 0))));
    (21, on (fun a _ _ -> made_decided [ a ] (fun d -> tell (dv d) nat (retn 0))))], Answers 3;
  "D8b. a rule tells a decided hole another value than its rule decides: refused",
  [ (10, fixed (giving 1 [ 20; 21 ] (fun hs -> made_decided [ List.hd hs ] (fun d -> head (dv d) ret))));
    (20, on (fun a _ _ -> made_decided [ a ] (fun d -> decide d nat (retn 0))));
    (21, on (fun a _ _ -> made_decided [ a ] (fun d -> tell (dv d) bool (retn 0))))], Refuses;
  "I1. two runs read ?h's head and tell ?h its imitation: nothing moves, List",
  [ (10, fixed (giving 1 [ 20; 21; 22 ] (fun hs -> head (List.hd hs) ret)));
    (20, on (fun a _ _ -> parts_of a (fun ps -> tell a (lst (List.hd ps)) (retn 0))));
    (21, on (fun a _ _ -> parts_of a (fun ps -> tell a (lst (List.hd ps)) (retn 0))));
    (22, eq (fun a _ _ -> tell a (lst nat)))], Answers list_;
  "IMa. ?h = List(Nat): the part of its imitation settles at Nat",
  [ (10, fixed (giving 1 [ 20 ] (fun hs -> parts_of (List.hd hs) (fun ps -> settled_at (List.hd ps) (fun r -> same r nat (retn 1) (retn 2))))));
    (20, eq (fun a _ _ -> tell a (lst nat)))], Answers 1;
  "IMb. ?h = List(?d) and List(Nat): ?d is Nat",
  [ (10, fixed (giving 2 [ 20; 22 ] (fun hs -> settled_at (List.nth hs 1) (fun r -> same r nat (retn 1) (retn 2)))));
    (20, eq (fun a _ _ -> tell a (lst nat)));
    (22, on (fun a b _ -> tell a (lst b) (retn 0)))], Answers 1;
  "IMc. ?h = List(Nat); a step reads ?h's head and tells ?d its part: ?d is Nat",
  [ (10, fixed (giving 2 [ 20; 22 ] (fun hs -> settled_at (List.nth hs 1) (fun r -> same r nat (retn 1) (retn 2)))));
    (20, eq (fun a _ _ -> tell a (lst nat)));
    (22, on (fun a b _ -> parts_of a (fun ps -> tell b (List.hd ps) (retn 0))))], Answers 1;
  "IMd. ?h, which nothing tells, beside a block that never reads it: the block answers",
  [ (10, fixed (giving 1 [] (fun _ -> retn 1)))], Answers 1;
  "IMJ1. ?h = List(?d) told by one step, its part read by another and told ?d, ?h = List(Nat) beside: ?d is Nat",
  [ (10, fixed (giving 2 [ 20; 22; 23 ] (fun hs -> settled_at (List.nth hs 1) (fun r -> same r nat (retn 1) (retn 2)))));
    (20, eq (fun a _ _ -> tell a (lst nat)));
    (22, on (fun a b _ -> tell a (lst b) (retn 0)));
    (23, on (fun a b _ -> parts_of a (fun ps -> tell b (List.hd ps) (retn 0))))], Answers 1;
  "IMJ3. ?h told List(next(3)) and List(4); a step reads ?h's part and tells ?d it: ?d settled at 4, the class's head",
  [ (10, fixed (giving 2 [ 20; 21; 22 ] (fun hs -> settled_at (List.nth hs 1) (fun r -> same r four_ (retn 1) (retn 2)))));
    (20, eq (fun a _ _ -> tell a (lst n3)));
    (21, eq (fun a _ _ -> tell a (lst four_)));
    (22, on (fun a b _ -> parts_of a (fun ps -> tell b (List.hd ps) (retn 0))))], Answers 1;
  "IMJ4. ?h = Pair(?c, ?d) by one step, Pair(Nat, Bool) beside, the second part read by another and told ?d: Bool",
  [ (10, fixed (giving 3 [ 20; 22; 23 ] (fun hs -> settled_at (List.nth hs 1) (fun r -> same r bool (retn 1) (retn 2)))));
    (20, eq (fun a _ _ -> tell a (pr nat bool)));
    (22, on (fun a b c -> tell a (pr c b) (retn 0)));
    (23, on (fun a b _ -> parts_of a (fun ps -> tell b (List.nth ps 1) (retn 0))))], Answers 1;
  "IM3. ?h told List(next(3)) and List(4): one imitation, its part one with both numbers, settled at 4",
  [ (10, fixed (giving 1 [ 20; 21 ] (fun hs -> parts_of (List.hd hs) (fun ps -> settled_at (List.hd ps) (fun r -> same r four_ (retn 1) (retn 2))))));
    (20, eq (fun a _ _ -> tell a (lst n3)));
    (21, eq (fun a _ _ -> tell a (lst four_)))], Answers 1;
  "S1. a hole told next(3) and 4, one number: settled at its head, 4",
  [ (10, fixed (giving 1 [ 20; 21 ] (fun hs -> settled_at (List.hd hs) (fun r -> same r four_ (retn 1) (retn 2)))));
    (20, eq (fun a _ _ -> tell a n3)); (21, eq (fun a _ _ -> tell a four_))], Answers 1;
  "S1o. a hole told next(3) and next(next(2)), no head: settled at the least by structure, next(next(2))",
  [ (10, fixed (giving 1 [ 20; 21 ] (fun hs -> settled_at (List.hd hs) (fun r -> same r (next (next (atom 2))) (retn 1) (retn 2)))));
    (20, eq (fun a _ _ -> tell a n3)); (21, eq (fun a _ _ -> tell a (next (next (atom 2)))))], Answers 1;
  "S2. S1 in an attempt, whose group settles the hole it made",
  [ (10, fixed (attempt (giving 1 [ 20; 21 ] (fun hs -> settled_at (List.hd hs) (fun r -> same r four_ (retn 1) (retn 2)))) ret (fun _ -> retn 99)));
    (20, eq (fun a _ _ -> tell a n3)); (21, eq (fun a _ _ -> tell a four_))], Answers 1;
  "S3. Pair(next(3), ?b) and Pair(4, Nat): ?a settled at its imitation read through, Pair(4, Nat), and ?b is Nat",
  [ (10, fixed (giving 2 [ 20; 21 ] (fun hs -> let a = List.nth hs 0 and b = List.nth hs 1 in
       settled_at a (fun r -> same r (pr four_ nat) (head b ret) (retn 2)))));
    (20, eq (fun a b _ -> tell a (pr n3 b))); (21, eq (fun a _ _ -> tell a (pr four_ nat)))], Answers 3;
  "S4. ?a told Pair(next(3), Nat), Pair(4, Nat) and Pair(?c, Nat): ?c settled at 4",
  [ (10, fixed (giving 3 [ 20; 21; 22 ] (fun hs -> settled_at (List.nth hs 2) (fun r -> same r four_ (retn 1) (retn 2)))));
    (20, eq (fun a _ _ -> tell a (pr n3 nat))); (21, eq (fun a _ _ -> tell a (pr four_ nat)));
    (22, eq (fun a _ c -> tell a (pr c nat)))], Answers 1;
  "S5. ?a told List(next(3)), ?b List(4) and List(?c), then ?a = ?b: ?c settled at 4",
  [ (10, fixed (giving 3 [ 20; 21; 22; 23 ] (fun hs -> settled_at (List.nth hs 2) (fun r -> same r four_ (retn 1) (retn 2)))));
    (20, eq (fun a _ _ -> tell a (lst n3))); (21, eq (fun _ b _ -> tell b (lst four_)));
    (22, eq (fun _ b c -> tell b (lst c))); (23, eq (fun a b _ -> tell a b))], Answers 1;
  "W1. a body reads ?a settled while a default of a later stage is still to choose: chosen first, 4",
  [ (10, fixed (attempt (giving 1 [ 50 ] (fun hs -> settled_at (List.hd hs) (fun r -> same r four_ (retn 1) (retn 2)))) ret (fun _ -> retn 99)));
    (50, eq (fun a _ _ -> tell a four_))], Answers 1;
  "W2. the same, the default telling 4 where propagation told next(3): settled at 4",
  [ (10, fixed (holes 1000 [] 1 (fun _ -> attempt (giving 1 [ 20; 50 ] (fun hs -> settled_at (List.hd hs) (fun r -> same r four_ (retn 1) (retn 2)))) ret (fun _ -> retn 99))));
    (20, eq (fun a _ _ -> tell a n3)); (50, eq (fun a _ _ -> tell a four_))], Answers 1;
  "HO1. ?a told next(3) and next(next(2)), its head read: answered at the barrier with the least by structure",
  [ (10, fixed (giving 1 [ 20; 21 ] (fun hs -> head (List.hd hs) ret)));
    (20, eq (fun a _ _ -> tell a n3)); (21, eq (fun a _ _ -> tell a (next (next (atom 2)))))], AnswersV (next (next (atom 2)));
  "WT1. ?a told sel(?y), a value whose head waits on ?y, and ?y = Bool beside: ?a is Nat",
  [ (10, fixed (giving 2 [ 20; 21 ] (fun hs -> head (List.hd hs) ret)));
    (20, eq (fun a y _ -> tell a (sel y))); (21, eq (fun _ y _ -> tell y bool))], Answers 3;
  "WT2. the same, ?y = Nat: ?a is Bool",
  [ (10, fixed (giving 2 [ 20; 21 ] (fun hs -> head (List.hd hs) ret)));
    (20, eq (fun a y _ -> tell a (sel y))); (21, eq (fun _ y _ -> tell y nat))], Answers 4;
  "WT3. ?a told sel(?y) and Bool, ?y = Bool beside: refused",
  [ (10, fixed (giving 2 [ 20; 21; 22 ] (fun hs -> head (List.hd hs) ret)));
    (20, eq (fun a y _ -> tell a (sel y))); (21, eq (fun _ y _ -> tell y bool)); (22, eq (fun a _ _ -> tell a bool))], Refuses;
  "TH1. ?a told the atoms 20 and 21, one number, two heads, read by head: the fault TwoHeads",
  [ (10, fixed (giving 1 [ 20; 21 ] (fun hs -> head (List.hd hs) ret)));
    (20, eq (fun a _ _ -> tell a (atom 20))); (21, eq (fun a _ _ -> tell a (atom 21)))], Faults;
  "TH4. ?x told 20 and 21 and read by head; beside it an attempt tells ?z = 20 and ?z = 21, whose equation is left in the attempt where a conflict of Nat and Bool fails it: the fault TwoHeads in every order",
  [ (10, fixed (giving 1 [ 20; 27 ] (fun _ -> or_99 (holes 802 [] 2 (fun zs ->
       checks [ 23 ] zs (tell (List.nth zs 1) nat (tell (List.nth zs 1) bool (retn 0))))))));
    (20, on (fun a _ _ -> tell a (atom 20) (tell a (atom 21) (retn 0))));
    (27, on (fun a _ _ -> head a (fun _ -> retn 0)));
    (23, on (fun z _ _ -> tell z (atom 20) (tell z (atom 21) (retn 0))))], Faults;
  "TH2. the same, read by no rule: no fault, the block answers",
  [ (10, fixed (giving 1 [ 20; 21 ] (fun _ -> retn 1)));
    (20, eq (fun a _ _ -> tell a (atom 20))); (21, eq (fun a _ _ -> tell a (atom 21)))], Answers 1;
  "TH3. ?a told 23() and 23(5), which the equation takes as one: the head 23 at two numbers of parts is two heads, read by head: the fault TwoHeads",
  [ (10, fixed (giving 1 [ 20; 21 ] (fun hs -> parts_of (List.hd hs) (fun ps -> retn (List.length ps)))));
    (20, eq (fun a _ _ -> tell a (atom 23))); (21, eq (fun a _ _ -> tell a (node 23 [ atom 5 ])))], Faults;
  "EQ1. ?x told checked(1) and checked(2), whose equation requires question 71: a verb its law does not read, where the equation waits for ever: refused as stuck",
  [ (10, fixed (made 0 [] (fun x -> tell x (checked 1) (tell x (checked 2) (retn 0)))));
    (71, fixed (retn 0))], Refuses;
  "EQ2. ?x told asking(1) and asking(3): the equation asks question 72, tells fact 5 = 3 and posts action 60, which tells fact 7, and accepts: 3",
  [ (10, fixed (try_ (made 0 [] (fun x -> tell x (asking 1) (tell x (asking 3)
       (final_value 5 (fun v -> final_value 7 (fun _ -> ret v))))))));
    (72, fixed (retn 0)); (60, fixed (tell_fact 7 (atom 1) (retn 0)))], AnswersV (atom 3);
  "EQ3. the same with asking(1) and asking(2), in an attempt: the equation rejects, and what its run told and posted goes with it; fact 5 told 4 after: 2",
  [ (10, fixed (try_ (made 0 [] (fun x -> attempt (tell x (asking 1) (tell x (asking 2) (retn 0)))
       (fun _ -> retn 1) (fun _ -> tell_fact 5 (atom 4) (retn 2))))));
    (72, fixed (retn 0)); (60, fixed (tell_fact 7 (atom 1) (retn 0)))], Answers 2;
  "WQ1. ?a, ?b, ?c told whole(1,?h), whole(2,?h), whole(3,?h) and made one, ?h told next(3): each equation reads the head of ?h, which a barrier answers, then takes the two as one: 0",
  [ (10, fixed (giving 4 [ 20; 21; 22; 24; 23 ] (fun _ -> retn 0)));
    (20, four (fun a _ _ h -> tell a (whole 1 h) (retn 0))); (21, four (fun _ b _ h -> tell b (whole 2 h) (retn 0)));
    (22, four (fun _ _ c h -> tell c (whole 3 h) (retn 0))); (24, four (fun _ _ _ h -> tell h (next (atom 3)) (retn 0)));
    (23, four (fun a b c _ -> tell a b (tell b c (retn 0))))], Answers 0;
  "WQ2. ?a told settled(?b) and settled(?c): the equation reads ?b settled, which nothing tells; a barrier says \"not proved\" to no equation's run, which waits there: refused as stuck",
  [ (10, fixed (giving 3 [ 20; 21 ] (fun _ -> retn 0)));
    (20, eq (fun a b _ -> tell a (settled_of b))); (21, eq (fun a _ c -> tell a (settled_of c)))], Refuses;
  "RQ1. ?x told rounding(1) and rounding(2): the equation asks question 40, which asks itself from 0 and answers 1, so its round goes again once and settles at 1, in the equation's run: 0",
  [ (10, fixed (made 0 [] (fun x -> tell x (rounding 1) (tell x (rounding 2) (retn 0)))));
    (40, fixed (asks 40 [] (fun _ -> retn 1)))], Answers 0;
  "RQ2. ?x told rounding(11) and rounding(12): the equation asks question 41, whose rule tells fact 5, told once, what it assumes; the round goes again from 1, and what its first pass told goes with it: fact 5 is 1",
  [ (10, fixed (try_ (made 0 [] (fun x -> tell x (rounding 11) (tell x (rounding 12) (final_value 5 ret))))));
    (41, fixed (asks 41 [] (fun v -> tell_fact 5 v (retn 1))))], AnswersV (atom 1);
  "LP1. ?x told 25(loop(0)) and 25(24(loop(0))): the equation joins loop(0) and 24(loop(0)), a class with no hole that reaches itself; a second block tells a hole of its own beside: ?x settles at 25(24(24(loop(0)))) in every order",
  [ (10, fixed (made 0 [] (fun x -> tell x (node 25 [ loop 0 ]) (tell x (node 25 [ node 24 [ loop 0 ] ]) (ret x)))));
    (11, fixed (made 1 [] (fun y -> tell y (node 26 [ atom 1; atom 2 ]) (retn 0))))], AnswersV (node 25 [ node 24 [ node 24 [ loop 0 ] ] ]);
  "K1. Holder: two questions that ask each other from 0: the kind rises to runs, the class asked first",
  [ (10, fixed (asks 40 [] (fun _ -> asks 41 [] ret)));
    (40, fixed (asks 41 [] (fun k -> same k (atom 0) (retn 1) (retn 1))));
    (41, fixed (asks 40 [] (fun c -> same c (atom 0) (retn 0) (retn 1))))], Answers 1;
  "K1b. the same, the kind asked first",
  [ (10, fixed (asks 41 [] ret));
    (40, fixed (asks 41 [] (fun k -> same k (atom 0) (retn 1) (retn 1))));
    (41, fixed (asks 40 [] (fun c -> same c (atom 0) (retn 0) (retn 1))))], Answers 1;
  "K2. no Second: the least that agrees, ghost and erased",
  [ (10, fixed (asks 40 [] (fun _ -> asks 41 [] ret)));
    (40, fixed (asks 41 [] (fun k -> same k (atom 0) (retn 0) (retn 2))));
    (41, fixed (asks 40 [] (fun c -> same c (atom 0) (retn 0) (retn 1))))], Answers 0;
  "K2b. the same, the kind asked first",
  [ (10, fixed (asks 41 [] ret));
    (40, fixed (asks 41 [] (fun k -> same k (atom 0) (retn 0) (retn 2))));
    (41, fixed (asks 40 [] (fun c -> same c (atom 0) (retn 0) (retn 1))))], Answers 0;
  "1. two producers, ?a = List(?U) and ?a = List(Nat): ?U = Nat",
  [ (10, fixed (giving 2 [ 20; 21 ] (fun hs -> head (List.nth hs 1) ret)));
    (20, eq (fun a u _ -> tell a (lst u))); (21, eq (fun a _ _ -> tell a (lst nat)))], Answers 3;
  "1b. the same, the reader of ?U a check beside them",
  [ (10, fixed (giving 3 [ 22; 20; 21 ] (fun hs -> head (List.nth hs 2) ret)));
    (20, eq (fun a u _ -> tell a (lst u))); (21, eq (fun a _ _ -> tell a (lst nat)));
    (22, on (fun _ u r -> head u (fun h -> tell r h (retn 0))))], Answers 3;
  "1c. the same, the reader of ?a: its head, List",
  [ (10, fixed (giving 2 [ 20; 21 ] (fun hs -> head (List.nth hs 0) ret)));
    (20, eq (fun a u _ -> tell a (lst u))); (21, eq (fun a _ _ -> tell a (lst nat)))], Answers list_;
  "2. a clash, ?a = List(?U) and ?a = Nat: refused",
  [ (10, fixed (giving 2 [ 20; 21 ] (fun hs -> head (List.nth hs 1) ret)));
    (20, eq (fun a u _ -> tell a (lst u))); (21, eq (fun a _ _ -> tell a nat))], Refuses;
  "2b. a clash below the head, List(Bool) and List(Nat): refused",
  [ (10, fixed (giving 1 [ 20; 21 ] (fun hs -> head (List.hd hs) ret)));
    (20, eq (fun a _ _ -> tell a (lst bool))); (21, eq (fun a _ _ -> tell a (lst nat)))], Refuses;
  "3. a chain, ?a = ?b, ?b = ?c, ?c = Nat: ?a = Nat",
  [ (10, fixed (giving 3 [ 20; 21; 22 ] (fun hs -> head (List.hd hs) ret)));
    (20, eq (fun a b _ -> tell a b)); (21, eq (fun _ b c -> tell b c)); (22, eq (fun _ _ c -> tell c nat))], Answers 3;
  "3b. the chain told the other way",
  [ (10, fixed (giving 3 [ 20; 21; 22 ] (fun hs -> head (List.hd hs) ret)));
    (20, eq (fun a b _ -> tell b a)); (21, eq (fun _ b c -> tell c b)); (22, eq (fun _ _ c -> tell c nat))], Answers 3;
  "4. a cycle, ?a = List(?b) and ?b = ?a: refused",
  [ (10, fixed (giving 2 [ 20; 21 ] (fun hs -> head (List.hd hs) ret)));
    (20, eq (fun a b _ -> tell a (lst b))); (21, eq (fun a b _ -> tell b a))], Refuses;
  "4b. a cycle through three: refused",
  [ (10, fixed (giving 3 [ 20; 21; 22 ] (fun hs -> head (List.hd hs) ret)));
    (20, eq (fun a b _ -> tell a (lst b))); (21, eq (fun _ b c -> tell b c)); (22, eq (fun a _ c -> tell c a))], Refuses;
  "4c. a cycle of one, ?a = List(?a): refused",
  [ (10, fixed (giving 1 [ 20 ] (fun hs -> head (List.hd hs) ret))); (20, eq (fun a _ _ -> tell a (lst a)))], Refuses;
  "5. a reader of the head of ?a.0 before anything is known, woken by ?a = List(?U), then ?U = Nat",
  [ (10, fixed (giving 3 [ 22; 20; 21 ] (fun hs -> head (List.nth hs 2) ret)));
    (22, on (fun a _ r -> head_at a [ 0 ] (fun h -> tell r h (retn 0))));
    (20, eq (fun a u _ -> tell a (lst u))); (21, eq (fun _ u _ -> tell u nat))], Answers 3;
  "5b. the head of ?a.1, ?a = Pair(Bool, ?U), ?U = Nat",
  [ (10, fixed (giving 3 [ 22; 20; 21 ] (fun hs -> head (List.nth hs 2) ret)));
    (22, on (fun a _ r -> head_at a [ 1 ] (fun h -> tell r h (retn 0))));
    (20, eq (fun a u _ -> tell a (pr bool u))); (21, eq (fun _ u _ -> tell u nat))], Answers 3;
  "7. a part computed from ?y by a rule: ?a = List(?r), ?r = f(?y), f(Bool) = Nat; ?a = List(Nat), ?y = Bool",
  [ (10, fixed (giving 3 [ 20; 21; 22; 23 ] (fun hs -> head (List.nth hs 1) ret)));
    (20, eq (fun a r _ -> tell a (lst r)));
    (21, on (fun _ r y -> head y (fun h -> same h bool (tell r nat (retn 0)) (tell r bool (retn 0)))));
    (22, eq (fun a _ _ -> tell a (lst nat))); (23, eq (fun _ _ y -> tell y bool))], Answers 3;
  "7b. the same, ?y = Nat: refused",
  [ (10, fixed (giving 3 [ 20; 21; 22; 23 ] (fun hs -> head (List.nth hs 1) ret)));
    (20, eq (fun a r _ -> tell a (lst r)));
    (21, on (fun _ r y -> head y (fun h -> same h bool (tell r nat (retn 0)) (tell r bool (retn 0)))));
    (22, eq (fun a _ _ -> tell a (lst nat))); (23, eq (fun _ _ y -> tell y nat))], Refuses;
  "6a. in an attempt, ?l made in it = List(?a) and = List(Nat): waits for ?a = Nat outside",
  [ (10, fixed (giving 1 [ 20 ] (fun hs -> let a = List.hd hs in
       or_99 (holes 1001 [] 1 (fun ls -> let l = List.hd ls in tell l (lst a) (tell l (lst nat) (head a ret)))))));
    (20, eq (fun a _ _ -> tell a nat))], Answers 3;
  "6b. the same, nothing told outside: the attempt is refused as stuck",
  [ (10, fixed (giving 1 [] (fun hs -> let a = List.hd hs in
       or_99 (holes 1001 [] 1 (fun ls -> let l = List.hd ls in tell l (lst a) (tell l (lst nat) (head a ret)))))))], Answers 99;
  "6c. the same, ?a = Bool outside: the attempt fails",
  [ (10, fixed (giving 1 [ 20 ] (fun hs -> let a = List.hd hs in
       or_99 (holes 1001 [] 1 (fun ls -> let l = List.hd ls in tell l (lst a) (tell l (lst nat) (head a ret)))))));
    (20, eq (fun a _ _ -> tell a bool))], Answers 99;
  "6d. a hole made in a kept attempt joins its frame: ?l = List(Nat) inside, ?a = ?l after",
  [ (10, fixed (giving 1 [] (fun hs -> let a = List.hd hs in
       attempt (holes 1001 [] 1 (fun ls -> let l = List.hd ls in tell l (lst nat) (ret l)))
         (fun l -> tell a l (head_at a [ 0 ] ret)) (fun _ -> retn 99))))], Answers 3;
  "6e. what a refused attempt bound goes with it: ?a = Bool inside, refused; ?a = Nat outside",
  [ (10, fixed (giving 1 [ 20 ] (fun hs -> let a = List.hd hs in
       attempt (holes 1001 [] 1 (fun ls -> let l = List.hd ls in tell l (lst bool) (refuse 1)))
         (fun _ -> head a ret) (fun _ -> head a ret))));
    (20, eq (fun a _ _ -> tell a nat))], Answers 3;
  "6f. inside an attempt, ?a made outside = List(?l): kept once ?a = List(Nat) outside entails it",
  [ (10, fixed (giving 1 [ 20 ] (fun hs -> let a = List.hd hs in
       or_99 (holes 1001 [] 1 (fun ls -> let l = List.hd ls in tell a (lst l) (head l ret))))));
    (20, eq (fun a _ _ -> tell a (lst nat)))], Answers 3;
  "6g. two producers side by side inside an attempt, on holes made in it",
  [ (10, fixed (or_99 (giving 2 [ 20; 21 ] (fun hs -> head (List.nth hs 1) ret))));
    (20, eq (fun a u _ -> tell a (lst u))); (21, eq (fun a _ _ -> tell a (lst nat)))], Answers 3;
  "6h. two producers inside an attempt, on a hole made outside, nothing told outside: refused as stuck",
  [ (10, fixed (giving 2 [] (fun hs -> or_99 (checks [ 20; 21 ] hs (head (List.nth hs 1) ret)))));
    (20, eq (fun a u _ -> tell a (lst u))); (21, eq (fun a _ _ -> tell a (lst nat)))], Answers 99;
  "6i. in an attempt, ?l = ?U (made outside) and ?l = Nat; ?U = Nat outside",
  [ (10, fixed (giving 1 [ 20 ] (fun hs -> let u = List.hd hs in
       or_99 (holes 1001 [] 1 (fun ls -> let l = List.hd ls in check 23 [ l; u ] (tell l nat (head l ret)))))));
    (20, eq (fun u _ _ -> tell u nat)); (23, eq (fun l u _ -> tell l u))], Answers 3;
  "6j. the same, nothing told outside: refused as stuck",
  [ (10, fixed (giving 1 [] (fun hs -> let u = List.hd hs in
       or_99 (holes 1001 [] 1 (fun ls -> let l = List.hd ls in check 23 [ l; u ] (tell l nat (head l ret)))))));
    (23, eq (fun l u _ -> tell l u))], Answers 99;
  "6k. the same, ?U = Bool outside: the attempt fails",
  [ (10, fixed (giving 1 [ 20 ] (fun hs -> let u = List.hd hs in
       or_99 (holes 1001 [] 1 (fun ls -> let l = List.hd ls in check 23 [ l; u ] (tell l nat (head l ret)))))));
    (20, eq (fun u _ _ -> tell u bool)); (23, eq (fun l u _ -> tell l u))], Answers 99;
  "6l. in an attempt, ?y = ?z and ?z = Nat; around, ?z = List(?y): the attempt fails",
  [ (10, fixed (giving 2 [ 20 ] (fun hs -> let y = List.nth hs 0 and z = List.nth hs 1 in
       or_99 (tell y z (tell z nat (head y ret))))));
    (20, eq (fun y z _ -> tell z (lst y)))], Answers 99;
  "8. ?w = ?z told in a frame that made ?z, read in a frame inside it; ?w = Nat outside",
  [ (10, fixed (holes 1002 [] 1 (fun ws -> let w = List.hd ws in
       check 23 [ w ] (attempt (holes 1003 [] 1 (fun zs -> tell w (List.hd zs) (or_99 (head w ret)))) ret (fun _ -> retn 98)))));
    (23, eq (fun w _ _ -> tell w nat))], Answers 3;
  "8b. ?y = ?z and ?y = ?w side by side in a frame that made ?z, ?y = ?w outside; ?w = Nat outside",
  [ (10, fixed (holes 1002 [] 2 (fun hs -> let y = List.nth hs 0 and w = List.nth hs 1 in
       tell y w (check 23 [ y; w ] (attempt (holes 1003 [] 1 (fun zs -> let z = List.hd zs in
         checks [ 21; 22 ] [ y; w; z ] (or_99 (head y ret)))) ret (fun _ -> retn 98))))));
    (21, on (fun y _ z -> tell y z (retn 0))); (22, on (fun y w _ -> tell y w (retn 0))); (23, on (fun _ w _ -> tell w nat (retn 0)))], Answers 3;
  "10. a trial tells ?a = List(Bool) of a hole made outside its frame, ?a = Nat beside the frame: the candidate fails, the frame is kept",
  [ (10, fixed (giving 1 [ 20 ] (fun hs -> or_99 (check 30 hs (retn 5)))));
    (20, eq (fun a _ _ -> tell a nat));
    (30, on (fun a _ _ -> attempt (tell a (lst bool) (retn 0)) (fun _ -> retn 0) (fun _ -> retn 0)))], Answers 5;
  "9. a round's ?y = Bool, which its frame refutes by ?u = ?y and ?u = Nat beside it: refused",
  [ (10, fixed (giving 2 [ 20; 21 ] (fun hs -> asks 25 hs ret)));
    (20, eq (fun u y _ -> tell u y)); (21, eq (fun u _ _ -> tell u nat));
    (25, fun args -> round 25 args (on (fun u y _ -> tell y bool (holes 1004 [] 1 (fun xs -> let x = List.hd xs in tell x u (head x ret)))) args) ret)], Refuses;
  "9b. a round tells ?y = Bool of a hole made outside it that nothing else binds: refused as stuck",
  [ (10, fixed (giving 2 [] (fun hs -> ruled 25 hs (fun _ -> head (List.nth hs 1) ret) (fun _ -> head (List.nth hs 1) ret))));
    (25, fun args -> asks 25 args (fun _ -> on (fun _ y _ -> tell y bool (retn 4)) args))], Refuses;
  "9h. the same, and ?y = Bool beside the round: Bool",
  [ (10, fixed (giving 2 [ 21 ] (fun hs -> ruled 25 hs (fun _ -> head (List.nth hs 1) ret) (fun _ -> head (List.nth hs 1) ret))));
    (21, eq (fun _ y _ -> tell y bool));
    (25, fun args -> asks 25 args (fun _ -> on (fun _ y _ -> tell y bool (retn 4)) args))], Answers 4;
  "9c. a round's first run tells ?y = Bool of a hole made outside, its second ?y = Nat: refused as stuck",
  [ (10, fixed (giving 2 [] (fun hs -> ruled 25 hs (fun _ -> head (List.nth hs 1) ret) (fun _ -> head (List.nth hs 1) ret))));
    (25, fun args -> round 25 args (on (fun _ y _ -> tell y bool (retn 4)) args) (fun x -> on (fun _ y _ -> tell y nat (ret x)) args))], Refuses;
  "9d. a first run tells ?x = ?u and ?x = Bool of its own ?x, the second ?x = Nat: refused as stuck",
  [ (10, fixed (giving 2 [] (fun hs -> asks 25 hs ret)));
    (25, fun args -> round 25 args (on (fun u _ _ -> holes 1004 [] 1 (fun xs -> let x = List.hd xs in tell x u (tell x bool (retn 4)))) args)
           (fun x -> holes 1004 [] 1 (fun xs -> tell (List.hd xs) nat (ret x))))], Refuses;
  "9e. the same, and ?u = Nat beside the round: refused",
  [ (10, fixed (giving 2 [ 21 ] (fun hs -> asks 25 hs ret)));
    (21, eq (fun u _ _ -> tell u nat));
    (25, fun args -> round 25 args (on (fun u _ _ -> holes 1004 [] 1 (fun xs -> let x = List.hd xs in tell x u (tell x bool (retn 4)))) args)
           (fun x -> holes 1004 [] 1 (fun xs -> tell (List.hd xs) nat (ret x))))], Refuses;
  "9f. a round reads its own ?x through ?x = ?u, and ?u = Nat beside it: Nat",
  [ (10, fixed (giving 2 [ 21 ] (fun hs -> asks 25 hs ret)));
    (21, eq (fun u _ _ -> tell u nat));
    (25, fun args -> asks 25 args (fun _ -> on (fun u _ _ -> holes 1004 [] 1 (fun xs -> let x = List.hd xs in tell x u (head x ret))) args))], Answers 3;
  "11. a round tells ?y = Bool, its frame ?y = ?w and ?w = Nat; a round inside reads the part of its own ?x = List(?w): refused",
  [ (10, fixed (giving 2 [ 20; 21 ] (fun hs -> asks 25 hs ret)));
    (20, eq (fun y w _ -> tell y w)); (21, eq (fun _ w _ -> tell w nat));
    (25, fun args -> round 25 args (on (fun y _ _ -> tell y bool (ruled 26 args ret (fun _ -> retn 0))) args) ret);
    (26, fun args -> round 26 args (on (fun _ w _ -> holes 1005 [] 1 (fun xs -> let x = List.hd xs in
                     tell x (lst w) (parts_of x (fun ps -> head (List.hd ps) (fun h -> same h bool (retn 1) never))))) args) ret)], Refuses;
  "12. a round tells ?x = ?u and ?x = Bool side by side, of its own ?x, reads ?x's head and is kept: ?u = Bool",
  [ (10, fixed (giving 1 [] (fun hs -> ruled 25 hs (fun _ -> head (List.hd hs) ret) (fun _ -> head (List.hd hs) ret))));
    (25, fun args -> round 25 args (on (fun u _ _ -> holes 1006 [] 1 (fun xs -> let x = List.hd xs in
                     checks [ 27; 28 ] [ x; u ] (head x (fun h -> same h bool (retn 0) never)))) args) ret);
    (27, on (fun x u _ -> tell x u (retn 0))); (28, on (fun x _ _ -> tell x bool (retn 0)))], Answers 4;
  "C1. an attempt's body reads ?a's head, which only a default of a later stage decides: Nat",
  [ (10, fixed (or_99 (giving 1 [ 50 ] (fun hs -> head (List.hd hs) ret))));
    (50, default (fun a _ _ -> a) nat)], Answers 3;
  "C1b. the same in the block's group",
  [ (10, fixed (giving 1 [ 50 ] (fun hs -> head (List.hd hs) ret)));
    (50, default (fun a _ _ -> a) nat)], Answers 3;
  "C1L. the same, the default telling List(Nat): the frame's reader, moved into the trial, takes ?a apart there: List",
  [ (10, fixed (giving 1 [ 50 ] (fun hs -> head (List.hd hs) ret)));
    (50, default (fun a _ _ -> a) (lst nat))], Answers list_;
  "FU1. block 0 makes ?h and posts choice 51; a frame posts choice 50, whose trial waits on ?h's head; the block then opens 51 around the frame, which moves under it whole: 0",
  [ (10, fixed (giving 1 [ 51 ] (fun hs -> attempt (check 50 hs (retn 0)) ret (fun _ -> retn 1))));
    (50, fun args -> check 60 args (retn 0));
    (51, fixed (retn 0));
    (60, on (fun a _ _ -> head a ret))], Answers 0;
  "FU2. a try makes ?a, ?x, ?h; a frame inside posts 60 and opens a frame that tells ?a = List(?x) and posts choice 50, whose trial waits on ?h; at the try's barrier 60 reads fact 8 whole and tells ?a = List(Nat) in the outer frame, which the trial's frame takes in, each layer by its nesting",
  [ (10, fixed (try_ (giving 3 [] (fun hs -> let a = List.nth hs 0 and x = List.nth hs 1 in
       attempt (check 60 hs (attempt (tell a (lst x) (check 50 hs (retn 0))) ret (fun _ -> retn 1))) ret (fun _ -> retn 2)))));
    (50, on (fun _ _ h -> head h ret));
    (60, on (fun a _ _ -> whole_value 8 (fun _ -> tell a (lst nat) (retn 0))))], Answers 2;
  "FB1. FU2 with a class: the outer frame tells ?b = wrap(List(List(Nat))); an attempt inside the inner frame holds List(List(?r)) for ?b and waits; choice 50's trial waits on ?h; at the try's barrier 60 reads fact 8 whole and tells ?b = List(List(?q)) in the outer frame; the trial, stuck, is given back",
  [ (10, fixed (try_ (giving 3 [] (fun hs -> let b = List.hd hs in
       attempt (tell b (wrap (lst (lst nat))) (check 60 hs (attempt (check 50 hs (or_99 (holes 600 [] 1 (fun rs -> tell b (lst (lst (List.hd rs))) never))))
                                                   ret (fun _ -> retn 1)))) ret (fun _ -> retn 2)))));
    (50, on (fun _ _ h -> head h ret));
    (60, on (fun b q _ -> whole_value 8 (fun _ -> tell b (lst (lst q)) (retn 0))))], Answers 2;
  "C1n. a default that tells with no attempt of its own: the engine's trial gives it up where it does not fit, Nat beside",
  [ (10, fixed (giving 1 [ 20; 50 ] (fun hs -> head (List.hd hs) ret)));
    (20, eq (fun a _ _ -> tell a nat)); (50, eq (fun a _ _ -> tell a bool))], Answers 3;
  "C2. two defaults, each deciding the other's hole through a rule: ?a = Nat first, ?b = Bool given up",
  [ (10, fixed (giving 2 [ 20; 21; 50; 51 ] (fun hs -> head (List.nth hs 1) ret)));
    (20, on (fun a b _ -> head a (fun _ -> tell b nat (retn 0))));
    (21, on (fun a b _ -> head b (fun _ -> tell a nat (retn 0))));
    (50, default (fun a _ _ -> a) nat); (51, default (fun _ b _ -> b) bool)], Answers 3;
  "C2b. the same where each default leads to a clash: both given up, refused as stuck",
  [ (10, fixed (giving 2 [ 20; 21; 50; 51 ] (fun hs -> head (List.nth hs 1) ret)));
    (20, on (fun a b _ -> head a (fun _ -> tell b nat (retn 0))));
    (21, on (fun a b _ -> head b (fun _ -> tell a bool (retn 0))));
    (50, default (fun a _ _ -> a) nat); (51, default (fun _ b _ -> b) bool)], Refuses;
  "C3. an attempt inside the block reads ?a, made outside it, which a default of the block decides: Nat",
  [ (10, fixed (giving 1 [ 50 ] (fun hs -> or_99 (head (List.hd hs) ret))));
    (50, default (fun a _ _ -> a) nat)], Answers 3;
  "C3b. the default posted inside that attempt: it binds ?a there, which the store around never entails: refused as stuck",
  [ (10, fixed (giving 1 [] (fun hs -> or_99 (check 50 hs (head (List.hd hs) ret)))));
    (50, default (fun a _ _ -> a) nat)], Answers 99;
  "C3c. two attempts nested, the inner reading ?a of the outer, which a default of the outer decides: Nat",
  [ (10, fixed (or_99 (giving 1 [ 50 ] (fun hs -> or_99 (head (List.hd hs) ret)))));
    (50, default (fun a _ _ -> a) nat)], Answers 3;
  "C5. two members, each with a default of its own, of stages 2 and 1: both stand",
  [ (10, fixed (giving 0 [ 22; 23 ] (fun _ -> retn 5)));
    (22, member 1007 58); (23, member 1008 51);
    (58, default (fun p _ _ -> p) nat); (51, default (fun q _ _ -> q) bool)], Answers 5;
  "C6. a default's trial waits on ?b; inside it a second's trial wakes an attempt's body by ?a = Nat, then clashes: refused as stuck",
  [ (10, fixed (giving 2 [ 50; 51 ] (fun hs -> or_99 (head (List.hd hs) ret))));
    (50, on (fun _ b _ -> attempt (head b (fun _ -> retn 0)) (fun _ -> retn 0) (fun _ -> retn 0)));
    (51, on (fun a _ _ -> attempt (tell a nat (tell a bool (retn 0))) (fun _ -> retn 0) (fun _ -> retn 0)))], Answers 99;
  "N1. a decider reads ?n settled, which nothing tells: not proved, 2",
  [ (10, fixed (giving 1 [] (fun hs -> settled_or (List.hd hs) (fun _ -> retn 1) (retn 2))))], Answers 2;
  "N2. a reader of ?a settled tells ?b what it read; a decider of ?b reads it at the second freeze: Nat",
  [ (10, fixed (giving 2 [ 20; 24 ] (fun hs -> settled_or (List.nth hs 1) ret (retn 2))));
    (20, eq (fun a _ _ -> tell a nat));
    (24, on (fun a b _ -> settled_at a (fun v -> tell b v (retn 0))))], Answers 3;
  "P1. two rules post one action, whose run posts a default ?a = Nat; a default ?a = Bool at a later place: Nat",
  [ (10, fixed (giving 1 [ 22; 51; 23 ] (fun hs -> head (List.hd hs) ret)));
    (22, fun args -> check 60 args (retn 0)); (23, fun args -> check 60 args (retn 0));
    (60, fun args -> check 50 args (retn 0));
    (50, default (fun a _ _ -> a) nat); (51, default (fun a _ _ -> a) bool)], Answers 3;
  "X1. a block reads the head of ?y = next(3), which no head takes apart; a second block tells ?x = next(3) and ?x = 4 and leaves: next(3)",
  [ (10, fixed (made 0 [] (fun y -> tell y (next (atom 3)) (head y ret))));
    (11, fixed (made 1 [] (fun x -> tell x (next (atom 3)) (tell x (atom 4) (retn 0)))))], AnswersV (next (atom 3));
  "H1. hypotheses tried to the end: p takes h1, q finds nothing, so p's candidate fails and p takes h2, which q fits: ?x = 2",
  [ (10, fixed (giving 1 [ 52; 53 ] (fun hs -> head (List.hd hs) ret)));
    (52, on (fun a _ _ -> attempt (tell a (atom 1) (retn 0)) (fun _ -> retn 0)
               (fun _ -> attempt (tell a (atom 2) (retn 0)) (fun _ -> retn 0) (fun _ -> refuse 1))));
    (53, on (fun a _ _ -> attempt (tell a (atom 2) (retn 0)) (fun _ -> retn 0) (fun _ -> refuse 1)))], Answers 2;
  "H1e. the same, p's choice of candidate told its own hole: p took h2",
  [ (10, fixed (giving 2 [ 52; 53 ] (fun hs -> head (List.nth hs 1) ret)));
    (52, on (fun a e _ -> attempt (tell a (atom 1) (tell e (atom 11) (retn 0))) (fun _ -> retn 0)
               (fun _ -> attempt (tell a (atom 2) (tell e (atom 12) (retn 0))) (fun _ -> retn 0) (fun _ -> refuse 1))));
    (53, on (fun a _ _ -> attempt (tell a (atom 2) (retn 0)) (fun _ -> retn 0) (fun _ -> refuse 1)))], Answers 12;
  "H1b. the same, each candidate kept once its body answered: p keeps h1, q finds nothing, refused",
  [ (10, fixed (giving 1 [ 50; 51 ] (fun hs -> head (List.hd hs) ret)));
    (50, on (fun a _ _ -> attempt (tell a (atom 1) (retn 0)) (fun _ -> retn 0)
               (fun _ -> attempt (tell a (atom 2) (retn 0)) (fun _ -> retn 0) (fun _ -> refuse 1))));
    (51, on (fun a _ _ -> attempt (tell a (atom 2) (retn 0)) (fun _ -> retn 0) (fun _ -> refuse 1)))], Refuses;
  (* Facts. A block's rule that starts with an attempt opens the block's
     try, where its facts are told (`try_`). *)
  "F1. two rules tell fact 0 = 1 and = 2 in the block's try; the block reads it at least 2: 2",
  [ (10, fixed (try_ (giving 0 [ 20; 21 ] (fun _ -> at_least 0 (atom 2) (retn 2)))));
    (20, fixed (tell_fact 0 (atom 1) (retn 0))); (21, fixed (tell_fact 0 (atom 2) (retn 0)))], Answers 2;
  "F2. a rule tells fact 0 = 9, its final value; the block reads the final value: 9",
  [ (10, fixed (try_ (giving 0 [ 20 ] (fun _ -> final_value 0 ret))));
    (20, fixed (tell_fact 0 (atom 9) (retn 0)))], Answers 9;
  "F2b. fact 0 told 3, never final; the block reads its final value: stuck, refused",
  [ (10, fixed (try_ (giving 0 [ 20 ] (fun _ -> final_value 0 ret))));
    (20, fixed (tell_fact 0 (atom 3) (retn 0)))], Refuses;
  "F3. fact 5, told once, told 1 and 2 by two rules: a conflict of the try, refused",
  [ (10, fixed (try_ (giving 0 [ 20; 21 ] (fun _ -> retn 0))));
    (20, fixed (tell_fact 5 (atom 1) (retn 0))); (21, fixed (tell_fact 5 (atom 2) (retn 0)))], Refuses;
  "F3b. fact 5 told 1, 2 and 3 by three rules: a conflict of the try, refused",
  [ (10, fixed (try_ (giving 0 [ 20; 21; 22 ] (fun _ -> retn 0))));
    (20, fixed (tell_fact 5 (atom 1) (retn 0))); (21, fixed (tell_fact 5 (atom 2) (retn 0))); (22, fixed (tell_fact 5 (atom 3) (retn 0)))], Refuses;
  "F4. an attempt inside the try tells fact 0 = 2, which waits until the try holds 2; a rule tells it: 7",
  [ (10, fixed (try_ (giving 0 [ 20 ] (fun _ -> attempt (tell_fact 0 (atom 2) (retn 7)) ret (fun _ -> retn 8)))));
    (20, fixed (tell_fact 0 (atom 2) (retn 0)))], Answers 7;
  "F4b. the same, the rule tells 1: the attempt is stuck and refused, 8",
  [ (10, fixed (try_ (giving 0 [ 20 ] (fun _ -> attempt (tell_fact 0 (atom 2) (retn 7)) ret (fun _ -> retn 8)))));
    (20, fixed (tell_fact 0 (atom 1) (retn 0)))], Answers 8;
  "F5. an attempt inside the try tells fact 5 = 2 where the try told it 1: the attempt fails, 8",
  [ (10, fixed (try_ (giving 0 [ 20 ] (fun _ -> attempt (tell_fact 5 (atom 2) (retn 7)) ret (fun _ -> retn 8)))));
    (20, fixed (tell_fact 5 (atom 1) (retn 0)))], Answers 8;
  "F6. two rules add 1 and 2 to fact 8, read whole; the block reads it whole at the try's barrier: 2",
  [ (10, fixed (try_ (giving 0 [ 20; 21 ] (fun _ -> whole_value 8 ret))));
    (20, fixed (tell_fact 8 (atom 1) (retn 0))); (21, fixed (tell_fact 8 (atom 2) (retn 0)))], Answers 2;
  "F7. the reader of fact 8 whole tells it 3 once it has read it: the fault FedBack",
  [ (10, fixed (try_ (giving 0 [ 20 ] (fun _ -> whole_value 8 (fun v -> tell_fact 8 (atom 3) (ret v))))));
    (20, fixed (tell_fact 8 (atom 1) (retn 0)))], Faults;
  "F8. a choice's trial adds 4 to fact 8 before the freeze: 4",
  [ (10, fixed (try_ (giving 0 [ 20; 50 ] (fun _ -> whole_value 8 ret))));
    (20, fixed (tell_fact 8 (atom 1) (retn 0)));
    (50, fixed (attempt (tell_fact 8 (atom 4) (retn 0)) (fun _ -> retn 0) (fun _ -> retn 0)))], Answers 4;
  "F9. block 0 tells block 1's fact 10: a conflict, refused",
  [ (10, fixed (try_ (tell_fact 10 (atom 1) (retn 0))))], Refuses;
  "F10. a rule waits on fact 0 at least 2, then tells fact 1 = 9; another tells fact 0 = 2; the block reads fact 1 final: 9",
  [ (10, fixed (try_ (giving 0 [ 20; 21 ] (fun _ -> final_value 1 ret))));
    (20, fixed (at_least 0 (atom 2) (tell_fact 1 (atom 9) (retn 0)))); (21, fixed (tell_fact 0 (atom 2) (retn 0)))], Answers 9;
  "F11. an attempt inside the try tells fact 5 = 1, which the try never holds: stuck, refused, 0",
  [ (10, fixed (try_ (attempt (tell_fact 5 (atom 1) (retn 0)) (fun _ -> retn 1) (fun _ -> retn 0))))], Answers 0;
  "F12. a rule tells fact 0 = 2 beside an attempt and a rule that each tell ?a = 1, in either order, so that two states alike hold the tell in different layers: 0",
  [ (10, fixed (try_ (giving 1 [ 20; 21 ] (fun hs -> attempt (tell (List.hd hs) (atom 1) (retn 0)) ret (fun _ -> retn 8)))));
    (20, on (fun a _ _ -> tell a (atom 1) (retn 0)));
    (21, fixed (tell_fact 0 (atom 2) (retn 0)))], Answers 0;
  (* Sources: a run has a place where it is an action's, so these tell
     from actions, each at a place of its own. *)
  "P2. actions at two places tell fact 0 = 2; a third reads it at least 2 and tells fact 1 = 9: 9",
  [ (10, fixed (try_ (giving 0 [ 60; 61; 62 ] (fun _ -> final_value 1 ret))));
    (60, fixed (tell_fact 0 (atom 2) (retn 0))); (61, fixed (tell_fact 0 (atom 2) (retn 0)));
    (62, fixed (at_least 0 (atom 2) (tell_fact 1 (atom 9) (retn 0))))], Answers 9;
  "EX1. facts 5 and 6, told once, are told 1; an action at 60 reads 6 at least 1 and tells 5 = 2, one at 61 reads 5 at least 1 and tells 6 = 2: refused",
  [ (10, fixed (try_ (tell_fact 5 (atom 1) (tell_fact 6 (atom 1) (giving 0 [ 60; 61 ] (fun _ -> retn 0))))));
    (60, fixed (at_least 6 (atom 1) (tell_fact 5 (atom 2) (retn 0))));
    (61, fixed (at_least 5 (atom 1) (tell_fact 6 (atom 2) (retn 0))))], Refuses;
  "EX2. block 0's rule refuses with the value 0, its own refusal and not the engine's, and meets no conflict: refused by the rule",
  [ (10, fixed (try_ (refuse 0)))], Refuses;
  "EX3. block 0's rule gives the engine's refusal itself: refused",
  [ (10, fixed (Ret TakenBack))], Refuses;
  "EX4. block 0's question asks itself, with no assumption: refused",
  [ (10, fixed (Ask (datum 10 [], fun r -> Ret r)))], Refuses;
  "EX5. block 0 makes ?x, then attempts ?x = Nat and ?x = Bool in a frame and answers what the frame comes to: refused",
  [ (10, fixed (made 0 [] (fun x -> Attempt (tell x nat (tell x bool (retn 0)), fun r -> Ret r))))], Refuses;
  "EX6. block 0's try tells fact 5, told once, 1 and 2, then reads fact 8 whole and tells fact 5 = 3: refused",
  [ (10, fixed (try_ (tell_fact 5 (atom 1) (tell_fact 5 (atom 2) (whole_value 8 (fun _ -> tell_fact 5 (atom 3) (retn 0)))))))], Refuses;
  "EX7. block 0 makes ?a and ?b and tells ?a = ?b, then tells it again in a frame that answers 1, and answers what the frame comes to: 1",
  [ (10, fixed (giving 2 [] (fun hs -> let a = List.nth hs 0 and b = List.nth hs 1 in
       tell a b (Attempt (tell a b (retn 1), fun r -> Ret r)))))], Answers 1;
  "SC1. block 0 makes ?a and ?b; an action tells ?a = ?b beside a frame that tells it too and answers 1, else 2: 1",
  [ (10, fixed (giving 2 [ 60 ] (fun hs -> let a = List.nth hs 0 and b = List.nth hs 1 in
       attempt (tell a b (retn 1)) ret (fun _ -> retn 2))));
    (60, eq (fun a b _ -> tell a b))], Answers 1;
  "QP1. blocks 0 and 1 each tell a fact of theirs, told once, 1 and 2: each refused, with an error of its own",
  [ (10, fixed (try_ (tell_fact 5 (atom 1) (tell_fact 5 (atom 2) (retn 0)))));
    (11, fixed (try_ (tell_fact 15 (atom 1) (tell_fact 15 (atom 2) (retn 0)))))], Refuses;
  "QP2. block 1 tells fact 16 = 1 and its fact 15 1 and 2; block 0 reads fact 16 at least 1: both refused, block 0 as stuck",
  [ (10, fixed (try_ (at_least 16 (atom 1) (retn 0))));
    (11, fixed (try_ (tell_fact 16 (atom 1) (tell_fact 15 (atom 1) (tell_fact 15 (atom 2) (retn 0))))))], Refuses;
  "QP3. block 0's try asks questions 81 and 80, each at its place, which tell fact 5, told once, 2 and 1: refused, its error at 80",
  [ (10, fixed (try_ (asks 81 [] (fun _ -> asks 80 [] (fun _ -> retn 0)))));
    (80, fixed (tell_fact 5 (atom 1) (retn 0))); (81, fixed (tell_fact 5 (atom 2) (retn 0)))], Refuses;
  "CW1. block 0's try makes ?h and posts 60, which asks 25, a round telling fact 5 = 1 that opens a frame posting choice 50, whose trial waits on ?h; at the try's barrier the try reads fact 8 whole and tells fact 5 = 2, which the round, the frame and the trial each clash with: refused",
  [ (10, fixed (try_ (giving 1 [ 60 ] (fun _ -> whole_value 8 (fun _ -> tell_fact 5 (atom 2) (retn 0))))));
    (60, on (fun h _ _ -> asks 25 [ h ] (fun _ -> retn 0)));
    (25, on (fun h _ _ -> tell_fact 5 (atom 1) (attempt (check 50 [ h ] (head h ret)) ret (fun _ -> retn 0))));
    (50, on (fun h _ _ -> head h ret))], Refuses;
  "P3. actions at three places tell fact 5, told once, 1, 2 and 3: refused",
  [ (10, fixed (try_ (giving 0 [ 60; 61; 62 ] (fun _ -> retn 0))));
    (60, fixed (tell_fact 5 (atom 1) (retn 0))); (61, fixed (tell_fact 5 (atom 2) (retn 0))); (62, fixed (tell_fact 5 (atom 3) (retn 0)))], Refuses;
  "P4. actions at two places tell ?a = Nat; a third reads ?a's head and tells ?b it; one at a fourth tells ?b = Bool: refused",
  [ (10, fixed (try_ (giving 2 [ 60; 61; 62; 63 ] (fun hs -> head (List.nth hs 1) ret))));
    (60, eq (fun a _ _ -> tell a nat)); (61, eq (fun a _ _ -> tell a nat));
    (62, on (fun a b _ -> head a (fun h -> tell b h (retn 0)))); (63, eq (fun _ b _ -> tell b bool))], Refuses;
  "P5. a cycle told at two places, its head read at a third: refused",
  [ (10, fixed (giving 2 [ 60; 61; 62 ] (fun hs -> head (List.hd hs) ret)));
    (60, eq (fun a b _ -> tell a (lst b))); (61, eq (fun a b _ -> tell b a)); (62, on (fun a _ _ -> head a (fun _ -> retn 0)))], Refuses;
  "P6. a decided hole decided Nat and Bool at two places: refused",
  [ (10, fixed (made_decided [] (fun d -> checks [ 60; 61 ] [ dv d ] (Bound (d, ret)))));
    (60, on (fun x _ _ -> match term x with HoleT (Described (b, Decides w)) -> decide (DecidedHole (b, w)) nat (retn 0) | _ -> refuse 9));
    (61, on (fun x _ _ -> match term x with HoleT (Described (b, Decides w)) -> decide (DecidedHole (b, w)) bool (retn 0) | _ -> refuse 9))], Refuses;
  (* Two blocks and three. A block reads another's fact once it has left. *)
  "X2. block 1 tells its fact 10 = 3 and leaves; block 0 reads it at least 3: 3",
  [ (10, fixed (try_ (at_least 10 (atom 3) (retn 3))));
    (11, fixed (try_ (tell_fact 10 (atom 3) (retn 0))))], Answers 3;
  "X3. block 0 reads block 1's fact 10 final; block 1 leaves it at 3: stuck, refused",
  [ (10, fixed (try_ (final_value 10 ret)));
    (11, fixed (try_ (tell_fact 10 (atom 3) (retn 0))))], Refuses;
  "X4. both blocks post one action, whose run makes a hole of its block and tells it Nat; each reads the hole's head: Nat",
  [ (10, fixed (try_ (check 60 [] (made 0 [] (fun e -> head e ret)))));
    (11, fixed (try_ (check 60 [] (made 0 [] (fun e -> head e ret)))));
    (60, fixed (made 0 [] (fun e -> tell e nat (retn 0))))], Answers 3;
  "X5. block 1 tells its fact 15 = List(?x), then ?x = Nat; block 0 reads the fact, and the head of its part: Nat",
  [ (10, fixed (try_ (final_value 15 (fun v -> match term v with
         | Node (_, [ p ]) -> if is_hole_v p then head p ret else ret p | _ -> refuse 5))));
    (11, fixed (try_ (made 0 [] (fun x -> tell_fact 15 (lst x) (tell x nat (retn 0))))))], Answers 3;
  "X6. block 0's try reads the head of ?y = next(3); block 1 tells ?x = next(3) and ?x = 4 and leaves: next(3)",
  [ (10, fixed (try_ (made 0 [] (fun y -> tell y (next (atom 3)) (head y ret)))));
    (11, fixed (made 1 [] (fun x -> tell x (next (atom 3)) (tell x (atom 4) (retn 0)))))], AnswersV (next (atom 3));
  "X7. block 2 tells fact 20 = 2; block 1 reads it at least 2 and tells fact 10 = 3; block 0 reads fact 10 at least 3: 3",
  [ (10, fixed (try_ (at_least 10 (atom 3) (retn 3))));
    (11, fixed (try_ (at_least 20 (atom 2) (tell_fact 10 (atom 3) (retn 0)))));
    (12, fixed (try_ (tell_fact 20 (atom 2) (retn 0))))], Answers 3;
  "X8. blocks 0 and 1 each read the other's fact: neither leaves",
  [ (10, fixed (try_ (at_least 10 (atom 1) (tell_fact 0 (atom 1) (retn 0)))));
    (11, fixed (try_ (at_least 0 (atom 1) (tell_fact 10 (atom 1) (retn 0)))))], Undecided;
  "X9. block 1 reads block 0's fact 0 final; block 0 tells it 9 and leaves: 0, and block 1 9",
  [ (10, fixed (try_ (tell_fact 0 (atom 9) (retn 0))));
    (11, fixed (try_ (final_value 0 ret)))], Answers 0;
  "X10. both blocks make a hole by one description, tell it next(3), and read its head; block 1 also tells it 4: next(3), and block 1 4",
  [ (10, fixed (try_ (made 0 [] (fun y -> tell y (next (atom 3)) (head y ret)))));
    (11, fixed (try_ (made 0 [] (fun y -> tell y (next (atom 3)) (tell y (atom 4) (head y ret))))))], AnswersV (next (atom 3));
  "X11. block 0 tells its fact 5 = 1 and then 2, a conflict of its try, refused; block 1's try reads ?y settled, not proved, then tells its fact 15 = 1 and then 2: refused",
  [ (10, fixed (try_ (tell_fact 5 (atom 1) (tell_fact 5 (atom 2) (retn 0)))));
    (11, fixed (try_ (made 0 [] (fun y -> settled_or y (fun _ -> retn 1) (tell_fact 15 (atom 1) (tell_fact 15 (atom 2) (retn 2)))))))], Refuses;
  "X12. block 0's try reads ?y settled, not proved; block 1 tells its fact 10 = 3 and leaves beside it: 2",
  [ (10, fixed (try_ (made 0 [] (fun y -> settled_or y (fun _ -> retn 1) (retn 2)))));
    (11, fixed (try_ (tell_fact 10 (atom 3) (retn 0))))], Answers 2;
  (* Steps beside a barrier: of its block, which none should be, and of
     another block. *)
  "BS1. block 0's try holds a check waiting on ?a, which nothing tells, beside a frame whose trial reads ?z settled, not proved: refused as stuck; block 1 tells its fact 10 = 3, attempts, and leaves beside it",
  [ (10, fixed (try_ (giving 1 [ 24 ] (fun hs -> or_99 (check 30 hs (retn 5))))));
    (11, fixed (try_ (tell_fact 10 (atom 3) (or_99 (retn 0)))));
    (24, on (fun a _ _ -> head a (fun _ -> retn 0)));
    (30, fixed (made 0 [] (fun z -> settled_or z (fun _ -> retn 1) (retn 2))))], Refuses;
  "BS2. the same in block 0's group, with no try, and the trial's frame the block's group",
  [ (10, fixed (giving 1 [ 24; 30 ] (fun _ -> retn 5)));
    (11, fixed (try_ (tell_fact 10 (atom 3) (or_99 (retn 0)))));
    (24, on (fun a _ _ -> head a (fun _ -> retn 0)));
    (30, fixed (made 0 [] (fun z -> settled_or z (fun _ -> retn 1) (retn 2))))], Refuses;
  "BS3. a trial's run posts a check reading ?z's head and a choice of a later stage whose trial tells ?z = Bool, then reads ?z settled and tells ?a nothing: refused as stuck; block 1 leaves beside",
  [ (10, fixed (try_ (giving 1 [ 30 ] (fun hs -> head (List.hd hs) ret))));
    (11, fixed (try_ (tell_fact 10 (atom 3) (retn 0))));
    (24, on (fun a _ _ -> head a (fun _ -> retn 0)));
    (30, on (fun a _ _ -> made 0 [ a ] (fun z -> checks [ 24; 58 ] [ z ] (settled_or z (fun _ -> retn 1) (tell a nat (retn 2))))));
    (58, on (fun z _ _ -> attempt (tell z bool (retn 0)) (fun _ -> retn 0) (fun _ -> retn 0)))], Refuses;
  "B1. three blocks, each try reads ?y settled, not proved: 2",
  [ (10, fixed (try_ (made 0 [] (fun y -> settled_or y (fun _ -> retn 1) (retn 2)))));
    (11, fixed (try_ (made 0 [] (fun y -> settled_or y (fun _ -> retn 1) (retn 2)))));
    (12, fixed (try_ (made 0 [] (fun y -> settled_or y (fun _ -> retn 1) (retn 2)))))], Answers 2;
  "B2. block 0's try reads ?y settled beside a check that waits on block 1's fact 10 at least 3; block 1 tells it 3 and leaves: 2",
  [ (10, fixed (try_ (giving 1 [ 20 ] (fun hs -> settled_or (List.hd hs) (fun _ -> retn 1) (retn 2)))));
    (20, fun _ -> at_least 10 (atom 3) (retn 0));
    (11, fixed (try_ (tell_fact 10 (atom 3) (retn 0))))], Answers 2;
  "B3. block 0's default opens a trial in its frame; block 1 reads ?y settled and tells its fact 10 beside it: Nat",
  [ (10, fixed (giving 1 [ 50 ] (fun hs -> head (List.hd hs) ret)));
    (50, default (fun a _ _ -> a) nat);
    (11, fixed (try_ (made 0 [] (fun y -> settled_or y (fun _ -> retn 1) (tell_fact 10 (atom 3) (retn 2))))))], Answers 3;
  "B4. block 1 tells ?x = List(?x), a cycle refused at its step's end; block 0's try reads ?y settled: 2",
  [ (10, fixed (try_ (made 0 [] (fun y -> settled_or y (fun _ -> retn 1) (retn 2)))));
    (11, fixed (try_ (made 0 [] (fun x -> tell x (lst x) (retn 0)))))], Answers 2;
  "B5. block 0's try reads ?y settled beside a check that waits on block 1's fact 15, which block 1 tells 1 and 2, a conflict: block 1 refused leaves no value, block 0 refused as stuck",
  [ (10, fixed (try_ (giving 1 [ 20 ] (fun hs -> settled_or (List.hd hs) (fun _ -> retn 1) (retn 2)))));
    (20, fun _ -> at_least 15 (atom 1) (retn 0));
    (11, fixed (try_ (tell_fact 15 (atom 1) (tell_fact 15 (atom 2) (retn 0)))))], Refuses;
  ]

(* ------------------------------------------------------------ random programs *)

(* Three holes, two or three producers beside each other, each telling
   one or two equations of atoms, List, Pair and the holes; the block reads
   the head of one hole. The verdict expected is an independent unifier's
   over all the equations at once: a clash or a cycle refuses, a hole left
   open is refused as stuck. *)
type spec = H of int | A of int | L of spec | P of spec * spec
let rec build hs = function
  | H i -> List.nth hs i | A n -> atom n | L s -> lst (build hs s) | P (a, b) -> pr (build hs a) (build hs b)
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
    | H _ -> Refuses | A n -> Answers n | L _ -> Answers list_ | P _ -> Answers pair
let random_program st =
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
  let rule eqs = fun args -> List.fold_right (fun (i, v) k -> tell (List.nth args i) (build args v) k) eqs (retn 0) in
  (name, (10, fun _ -> giving 3 codes (fun hs -> head (List.nth hs target) ret)) :: List.map2 (fun c eqs -> (c, rule eqs)) codes producers,
   reference (List.concat producers) target)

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
      List.sort_uniq compare g.frozen, List.sort_uniq compare g.heads_read,
      List.sort_uniq compare (List.map (fun (Conflict (w, from), x) -> ms (w, List.sort_uniq compare (List.map ms from), x)) g.met_here),
      List.sort_uniq compare g.kept_makers)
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
  | FedBack _ -> "FedBack" | TwoHeads _ -> "TwoHeads" | OneHoleTwoUnknowns _ -> "OneHoleTwoUnknowns"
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
  | SettledValue _ | WholeValue _ -> "AtBarrier"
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
  | IHeadRead (g, x) -> Printf.sprintf "head of ?%s read in %s" (hole_text x) (ints g)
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
  let stack = ref [ (fingerprint s0, s0, None, None) ] in
  while !stack <> [] do
    let (fp, s, parent, into) = List.hd !stack in
    stack := List.tl !stack;
    if not (Hashtbl.mem seen fp) then begin
      Hashtbl.replace nodes fp { st = s; parent; into };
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
              let e = (b, left_with s b) in if not (List.mem e !leaves) then leaves := e :: !leaves end) s'.verdicts) states_next;
        if next = [] then begin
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
                                                    posted = List.rev g.posted; frozen = List.rev g.frozen; heads_read = List.rev g.heads_read;
                                                    met_here = List.rev g.met_here; kept_makers = List.rev g.kept_makers }) s.groups }
(* What a trial set aside, read as `alike` reads it (`saved_alike`): its
   lists as multisets, and in each group and task its own lists too. *)
let sort_ms l = List.sort (fun a b -> compare (ms a) (ms b)) l
let normal_group g =
  { g with facts = sort_ms g.facts; equations = sort_ms g.equations; made = sort_ms g.made; posted = sort_ms g.posted;
           frozen = sort_ms g.frozen; heads_read = sort_ms g.heads_read; met_here = sort_ms g.met_here;
           kept_makers = sort_ms g.kept_makers }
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
let target_view s g = function
  | OnFact f -> ms (Option.map (fun t -> t.holds) (held language s g f), gone s (language.owner f), conflicting_in language s g (OnFact f))
  | OnHole y -> ms (List.sort_uniq compare (class_of s g (hv y)), made_around s g y, decision_of language s g y, conflicting_in language s g (OnHole y))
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
                                    | HeadOver (k', us) -> k' = k && List.length us = List.length ps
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
               | HeadOver (k, xs), HeadOver (k', ys) when k = k' && List.length xs = List.length ys ->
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
      else Some (ms (h.gid, h.up, ms h.kind_of_group, h.opened_at, h.main, h.ends, uniq h.frozen, uniq h.heads_read,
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

(* A program that gives the rule 11 runs a second block, whose question
   it is, and one that gives 12 a third; the verdict read is the first
   block's. *)
let blocks_of rs = if List.mem_assoc 12 rs then [ 0; 1; 2 ] else if List.mem_assoc 11 rs then [ 0; 1 ] else [ 0 ]
let check (name, rs, expected) =
  rules := rs;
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
    | Answers n -> v = "answer " ^ content (atom n)
    | AnswersV x -> v = "answer " ^ content x
    | Refuses -> String.length v >= 7 && String.sub v 0 7 = "refused"
    | Faults -> String.length v > 5 && String.sub v 0 5 = "fault"
    | Undecided -> v = "undecided" in
  let ok = alike && ends <> [] && List.for_all verdict_ok ends && unmet = 0 && not cut && !ill_formed = ill_before in
  (* every program, named and drawn, is run again explaining; inside the
     explaining run only the named ones are checked step by step *)
  if checks_wanted && Sys.getenv_opt "EXPLAIN" <> Some "0" && not cut then measured "(the explaining runs)" (fun () -> explain ends);
  if not ok then incr failures;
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

