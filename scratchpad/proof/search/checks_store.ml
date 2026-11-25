(* What the Rust's store of a block is checked against
   (`luminus_machine/tests/store.rs`): for each state the search reaches,
   each group's layer as the store holds it, what every view reads of
   its classes, and what each tell, decision, read of a head and fact
   told that a task of the state could take leaves in every layer.
   `STORE=1` writes them to the reference's `store.cases`, each state's
   store once over every program the run takes. A view names each class
   of a value its store names or of a hole its chain made, once.

   A state is written as its groups, outer first, each
   `(group GID UP KIND FAILED (equations (A B BY-RULE) ...)
     (equated (A B) ...) (made X ...) (kept X ...) (facts (F V) ...))`;
   a view as `(view GID (class (MEMBER ...) CANONICAL) ... (hole X
   SETTLED HEAD))`; a tell as `(tell GID A B ABOUT KEPT-FROM)`, a decision
   as `(decide GID X V)`, a read of a head as `(head GID X H N)` and a
   fact as `(fact GID F V)`, each followed by `(after GROUP ... (tasks
   (GID A B ABOUT) ...))`, each group it changed and the equation tasks
   it adds, or `(refused)` where a fact's view refuses it; no case removes
   a group. *)
open Engine
open Holes

let storing = Sys.getenv_opt "STORE" = Some "1"

let gid_sexp g = "(" ^ String.concat " " (List.map string_of_int g) ^ ")"
let kind_sexp = function
  | Root -> "root" | OfBlock _ -> "block" | Try _ -> "try" | Frame -> "frame" | Trial _ -> "trial" | Round _ -> "round"
let opt f = function Some x -> f x | None -> "none"
let words f l = String.concat "" (List.map (fun x -> " " ^ f x) l)

let group_sexp (g : group) =
  Printf.sprintf "(group %s %s %s %b (equations%s) (equated%s) (made%s) (kept%s) (facts%s))"
    (gid_sexp g.gid) (gid_sexp g.up) (kind_sexp g.kind_of_group) (match g.main with Some Failed -> true | _ -> false)
    (words (fun e -> Printf.sprintf "(%s %s %b)" (value_sexp e.one) (value_sexp e.other) e.by_rule) g.equations)
    (words (function Equated (a, b) -> Printf.sprintf "(%s %s)" (value_sexp a) (value_sexp b) | Performed _ -> "")
       (List.filter (function Equated _ -> true | _ -> false) g.posted))
    (words hole_sexp g.made) (words hole_sexp g.kept_makers)
    (words (fun (f, t) -> Printf.sprintf "(%d %s)" f (value_sexp t.holds)) (latest g.facts))

(* The groups outer first, Root left out: the store is a block's. *)
let groups_of s =
  let depth g = List.length (chain s g.gid) in
  List.map group_sexp (List.stable_sort (fun a b -> compare (depth a) (depth b)) (List.filter (fun g -> g.gid <> []) s.groups))
let groups_sexp s = String.concat "" (List.map (fun g -> " " ^ g) (groups_of s))

let equation_tasks s =
  List.filter_map (fun t -> match t.origin_of, t.stack with
      | Equating (a, b, about), [ EquationOf (_, _, _, []) ] when List.hd t.name = 0 -> Some (t.group_of, a, b, about)
      | _ -> None) s.tasks
let tasks_sexp before after =
  let old = equation_tasks before in
  "(tasks" ^ words (fun (g, a, b, about) -> Printf.sprintf "(%s %s %s %s)" (gid_sexp g) (value_sexp a) (value_sexp b) (opt hole_sexp about))
    (List.filter (fun t -> not (List.mem t old)) (equation_tasks after)) ^ ")"
let after_sexp before after =
  match after.faulted with
  | Some f -> "(after (fault " ^ fault_text f ^ "))"
  | None ->
      let old = groups_of before in
      "(after" ^ String.concat "" (List.filter_map (fun g -> if List.mem g old then None else Some (" " ^ g)) (groups_of after))
      ^ " " ^ tasks_sexp before after ^ ")"

(* What a view reads: each value its store names and each hole its chain
   made, by its class. *)
let view_sexp s (g : group) =
  let store = store_at s g.gid in
  let made = List.concat_map (fun h -> made_of s h) (chain s g.gid) in
  let sides = List.sort_uniq compare (List.concat_map (fun e -> [ e.one; e.other ]) store @ List.map hv made) in
  let classes = words (fun cl ->
      Printf.sprintf "(class (%s) %s)" (String.concat " " (List.map value_sexp cl))
        (opt value_sexp (canonical language (values_in language cl))))
      (List.sort_uniq compare (List.map (fun v -> List.sort_uniq compare (class_of s g.gid v)) sides)) in
  let holes = words (fun v -> let x = as_hole v in
      Printf.sprintf "(hole %s %s %s)" (hole_sexp x) (opt value_sexp (settled_value language s g.gid x))
        (opt (fun (h, n) -> Printf.sprintf "(%d %d)" h n) (class_head language s g.gid x)))
      (List.filter is_hole_v sides) in
  if sides = [] then "" else Printf.sprintf "(view %s%s%s)" (gid_sexp g.gid) classes holes

let teller about = { told_from = []; about }

(* What a task of [s] could tell, decide, read or tell of a fact, taken
   as the step takes it but for the task's own going on. *)
let cases s =
  let live g = not (failed_at s g) in
  List.concat_map (fun (t : task) ->
      let g = t.group_of in
      if not (live g) || in_equation t.stack then [] else
      match t.program with
      | Tell (x, v, _) ->
          (match holes_in language (1 + depth v) v with
           | Some hs when List.for_all (made_around s g) (x :: hs) ->
               let about = match t.origin_of with Equating (_, _, x') -> x' | _ -> None in
               [ (Printf.sprintf "(tell %s %s %s %s none)" (gid_sexp g) (value_sexp (hv x)) (value_sexp v) (opt hole_sexp about),
                  Some (equated language s g (teller about) None false (hv x) v)) ]
           | _ -> [])
      | Decide (x, v, _) when made_around s g (decided_hole x) ->
          [ (Printf.sprintf "(decide %s %s %s)" (gid_sexp g) (hole_sexp (decided_hole x)) (value_sexp v),
             Some (decide language s g [] x v)) ]
      | HeadOf (x, _) ->
          (match class_head language s g x with
           | Some (h, n) when not (conflicting_in language s g (OnHole x)) ->
               [ (Printf.sprintf "(head %s %s %d %d)" (gid_sexp g) (hole_sexp x) h n, Some (read_head language s g [] x h n)) ]
           | _ -> [])
      | TellFact (f, v, _) when takes_tell language s g f ->
          [ (Printf.sprintf "(fact %s %d %s)" (gid_sexp g) f (value_sexp v), told_in language s g f { holds = v; told_by = [] }) ]
      | _ -> []) s.tasks
  (* each equation of a group whose body answered kept into the group
     around, as `keep` tells it, where neither is Root nor failed *)
  @ List.concat_map (fun (h : group) ->
      if h.gid = [] || h.up = [] || not (live h.gid) || (match h.main with Some (Answered (Ok _)) -> false | _ -> true) then [] else
      List.map (fun e ->
          (Printf.sprintf "(kept %s %s %s %s %b)" (gid_sexp h.up) (gid_sexp h.gid) (value_sexp e.one) (value_sexp e.other) e.by_rule,
           Some (kept_equation language s h.up h.gid e))) h.equations) s.groups

let written : (string, unit) Hashtbl.t = Hashtbl.create 4096
let lines : string list ref = ref []
let dump s =
  if s.faulted = None then begin
    let groups = groups_sexp s in
    let key = Digest.string (groups ^ String.concat "" (List.map fst (cases s))) in
    if not (Hashtbl.mem written key) then begin
      Hashtbl.add written key ();
      lines := ("(state" ^ groups ^ ")") :: !lines;
      List.iter (fun g -> let v = view_sexp s g in if v <> "" then lines := v :: !lines) s.groups;
      List.iter (fun (c, after) ->
          lines := (match after with Some a -> after_sexp s a | None -> "(refused)") :: c :: !lines) (cases s)
    end
  end

let () =
  if storing then begin
    let before = !state_reached in
    state_reached := (fun s -> before s; dump s);
    at_exit (fun () ->
        let path = Filename.concat (Sys.getenv "REFERENCE") "store.cases" in
        let oc = open_out_bin path in
        output_string oc "; the store's cases, written by holes.sh (STORE=1): checks_store.ml says what each line is\n";
        List.iter (fun l -> output_string oc l; output_char oc '\n') (List.rev !lines);
        close_out oc)
  end
