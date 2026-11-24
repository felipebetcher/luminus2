(* Cantor pairing realised as a table: every pair gets a fresh number
   from [offset] up, read back by the same table. It is a bijection on
   what it meets, so the design's equalities and decoding read the same,
   and a code never collides with the small literal values of the search
   (below [offset]). A number below [offset] reads back as (0, n): a
   literal is never a cell. *)
let offset = 1 lsl 24
let pairs : (int * int, int) Hashtbl.t = Hashtbl.create 4096
let back : (int, int * int) Hashtbl.t = Hashtbl.create 4096
let next = ref offset

let to_nat (x, y) =
  match Hashtbl.find_opt pairs (x, y) with
  | Some n -> n
  (* Codes are 16 apart: the design takes one or two more than a code as
     a value (`code (Some v)`, a hole's name), which must not be a later
     code. *)
  | None -> let n = !next in next := !next + 16; Hashtbl.add pairs (x, y) n; Hashtbl.add back n (x, y); n

let of_nat n =
  if n < offset then (0, n)
  else match Hashtbl.find_opt back n with Some p -> p | None -> (0, n)

(* The engine's imitation in the join, and its equations through an
   imitation alone (Machine.v, `imitating`, `through_imitation`): the
   search turns each off to compare. *)
let imitating = ref false
let through_imitation = ref false

(* Steps of the extracted evaluator: one at each call of `go`. *)
let steps = ref 0
let tick () = incr steps

(* Terms: a head over arguments, numbered from [term_base] up, one number
   for each term (equal by its shape, the same number), 16 apart as codes
   are, so one more than a term is no term. A number below it is a
   literal, an atom of its own, or a cell's name. *)
let term_base = 1 lsl 40
let terms : (int * int list, int) Hashtbl.t = Hashtbl.create 64
let term_back : (int, int * int list) Hashtbl.t = Hashtbl.create 64
let term_next = ref term_base
let make h args =
  match Hashtbl.find_opt terms (h, args) with
  | Some n -> n
  | None -> let n = !term_next in term_next := !term_next + 16; Hashtbl.add terms (h, args) n; Hashtbl.add term_back n (h, args); n
let parts v = if v >= term_base then Hashtbl.find_opt term_back v else None
