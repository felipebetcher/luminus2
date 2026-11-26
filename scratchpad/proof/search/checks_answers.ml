(* What a run must answer (../necessary/Answers.v): each statement
   checked on what the search reaches, a step's on every step, running and
   explaining, a run's on every end of the program, running and
   explaining. The run-wide ones read the explaining run step by step,
   which takes one order: what each block's own work refused or met there,
   and the places its runs stand at. *)
open Engine
open Holes

let refusal = function Ok _ -> false | Refused _ | TakenBack -> true
let is_answer = function Ok _ -> true | Refused _ | TakenBack -> false
(* The block whose own work [g] is: its try or its group is the attempt
   [g] is in, so a conflict there is the block's, not an attempt's. *)
let own_work s g = match kind_at s (attempt_of s g) with Try b | OfBlock b -> Some b | _ -> None
let root_of s = find_group s []
let kept_count s g = match find_group s (attempt_of s g) with Some h -> List.length h.met_here | None -> 0

(* What a return of [t] gives a frame that does not pass it to the rule:
   an action's refusal, a required answer answered otherwise, an equation
   refused, a block's question refused. None where the frame passes it on
   or the answer is no refusal. *)
let refused_return t = match t.program, t.stack with
  | Ret r, ActionOf _ :: _ when refusal r -> Some `Action
  | Ret r, RequireOf (q, a) :: _ when not (agrees language q a r) -> Some `Required
  | Ret r, EquationOf _ :: _ when refusal r -> Some `Equation
  | Ret r, BlockOf _ :: _ when refusal r -> Some `Block
  | _ -> None

(* `refusal_reaches_its_work`: a refusal returned to an action's frame, a
   required answer's or an equation's fails the attempt the task is in,
   running, or is kept there, explaining, or the run faults. *)
let refusal_reaches_its_work = tally "refusal_reaches_its_work"
let refusal_check s =
  List.iteri (fun i t ->
      match refused_return t with
      | Some (`Action | `Required | `Equation) when not (failed_at s t.group_of) ->
          (match step_task language s i t with
           | None -> ()
           | Some s1 ->
               let g = t.group_of in
               let met = s1.faulted <> None
                         || (match s.mode_of with
                             | Running -> failed_at s1 (attempt_of s g)
                             | Explaining -> failed_at s1 (attempt_of s g) || kept_count s1 g > kept_count s g) in
               note refusal_reaches_its_work met (fun () ->
                   Printf.printf "  the task at %s returns a refusal, and nothing meets it:\n" (ints t.name); show_state s))
      | _ -> ()) s.tasks

(* `root_holds_values_alone`: Root's layer holds the facts given and
   given back, each a value with no source, and nothing else. *)
let root_holds_values_alone = tally "root_holds_values_alone"
let root_check s =
  match root_of s with
  | None -> ()
  | Some r ->
      note root_holds_values_alone
        (r.equations = [] && r.made = [] && r.posted = [] && List.for_all (fun (_, t) -> t.told_by = []) r.facts)
        (fun () -> Printf.printf "  Root holds more than values:\n"; show_state s)

(* `root_moves_only_by_an_answer` and `answers_its_run`, on a step [s] to
   [s']: Root's facts change only where the step gives a block an answer;
   a block that answers answers what its question's run returned, read
   through its store, and names no hole. *)
let root_moves_only_by_an_answer = tally "root_moves_only_by_an_answer"
let answers_its_run = tally "answers_its_run"
let rec holds_no_hole v = match language.shape_of v with
  | IsHole _ -> false
  | HeadOver (_, ps) -> List.for_all holds_no_hole ps
  | Other | Waits -> true
let facts_of s = match root_of s with Some r -> ms (List.sort compare (List.map (fun (f, t) -> (f, t.holds)) r.facts)) | None -> ""
let step_check s s' =
  if s'.faulted = None then begin
    let fresh = List.filter (fun (b, _) -> not (List.mem_assoc b s.verdicts)) s'.verdicts in
    let answered = List.filter (fun (_, r) -> is_answer r) fresh in
    if facts_of s <> facts_of s' then
      note root_moves_only_by_an_answer (answered <> []) (fun () ->
          Printf.printf "  Root's facts move in a step that gives no block an answer, from:\n"; show_state s;
          Printf.printf "  to:\n"; show_state s');
    List.iter (fun (b, r) -> match r with
        | Ok w ->
            let ran = List.exists (fun t -> match t.program, t.stack with
                | Ret (Ok v), [ BlockOf b' ] -> b' = b && w = value_settled language s t.group_of v
                | _ -> false) s.tasks in
            note answers_its_run (ran && holds_no_hole w) (fun () ->
                Printf.printf "  block %d answers %s, not its run's answer read through its store, from:\n" b (value_sexp w);
                show_state s)
        | _ -> ()) answered
  end

(* `stuck_wakes_never`: a group a barrier refuses as stuck is one no other
   step can wake: beside the decision, no task inside it can step. *)
let stuck_wakes_never = tally "stuck_wakes_never"
let refuses_stuck s g =
  own_step language s g = None && ready_barrier language s g
  && not (List.exists (fun (c, _) -> within s c g) s.choices)
  && not (List.exists (fun t -> within s t.group_of g && reads_whole language s g t <> None) s.tasks)
  && not (List.exists (fun t -> within s t.group_of g && staged language t <> None) s.tasks)
let stuck_check s next =
  List.iter (fun h ->
      let g = h.gid in
      if g <> [] && settled language s g && refuses_stuck s g then begin
        let mine = match decision s g with Some d -> fingerprint (step_ends language d) | None -> "" in
        let stuck = stuck_inside s g in
        List.iter (fun s2 ->
            if s2.faulted = None && fingerprint s2 <> mine then
              List.iter (fun c ->
                  if find_group s2 c <> None && not (failed_at s2 c) then
                    note stuck_wakes_never
                      (List.for_all (fun (i, t) -> not (within s2 t.group_of c) || step_task language s2 i t = None)
                         (List.mapi (fun i t -> (i, t)) s2.tasks))
                      (fun () -> Printf.printf "  group %s refused as stuck in:\n" (ints c); show_state s;
                                 Printf.printf "  beside it, a task inside steps:\n"; show_state s2)) stuck) next
      end) s.groups

(* What a run of the program ends with: each running end's verdicts, and
   along the explaining run, the blocks whose own work refused and the
   places each block's runs stand at. *)
let running_ends : (block * result) list list ref = ref []
let work_refused : block list ref = ref []
let places_run : (block * place option) list ref = ref []
let explaining_end : state option ref = ref None
(* Each run of a program, running or explaining, ends with `run_ended`;
   the next state checked running is the next program's. *)
let run_over = ref false
let fresh_program () =
  if !run_over then begin
    running_ends := []; work_refused := []; places_run := []; explaining_end := None; run_over := false
  end

(* `undecided_only_on_each_other`: at an end with no fault, a block with
   no verdict waits, every task of it, on a fact of a block with no
   verdict either. *)
let undecided_only_on_each_other = tally "undecided_only_on_each_other"
let undecided_check s =
  List.iter (fun b ->
      if not (List.mem_assoc b s.verdicts) then begin
        let mine = List.filter (fun t -> t.works_for = b) s.tasks in
        note undecided_only_on_each_other
          (mine <> [] && List.for_all (fun t ->
               match waits_on language s t with
               | [] -> false
               | ws -> List.for_all (function OnFact f -> not (List.mem_assoc (language.owner f) s.verdicts) | OnHole _ -> false) ws) mine)
          (fun () -> Printf.printf "  block %d is left undecided at the end:\n" b; show_state s)
      end) !blocks

let () = add_state_check (fun s next ->
  fresh_program ();
  if s.faulted = None then begin
    refusal_check s;
    root_check s;
    List.iter (step_check s) next;
    stuck_check s next;
    if next = [] then begin
      if not (List.mem s.verdicts !running_ends) then running_ends := s.verdicts :: !running_ends;
      undecided_check s
    end
  end)

(* The one step the explanation takes: the task of the earliest name that
   can step, where it is a task's. *)
let explaining_task s =
  List.fold_left (fun acc (i, t) ->
      if step_task language s i t = None then acc else
        match acc with Some (_, u) when not (earlier language t.name u.name) -> acc | _ -> Some (i, t))
    None (List.mapi (fun i t -> (i, t)) s.tasks)

let () = add_explaining_check (fun s ->
  if s.faulted = None then begin
    refusal_check s;
    root_check s;
    List.iter (fun t -> let e = (t.works_for, run_place language t) in if not (List.mem e !places_run) then places_run := e :: !places_run) s.tasks;
    let refused b = if not (List.mem b !work_refused) then work_refused := b :: !work_refused in
    (* a task's return, where it is the step taken; a block's question
       returns by its block's own step, once nothing else of it runs *)
    (match explaining_task s with
     | Some (_, t) when refused_return t <> None -> Option.iter refused (own_work s t.group_of)
     | _ -> ());
    List.iter (fun t -> match refused_return t with Some `Block -> refused t.works_for | _ -> ()) s.tasks;
    match steps language s with
    | [] -> explaining_end := Some s; undecided_check s
    | next -> List.iter (step_check s) next
  end)

(* A block whose question opens its try as its first step answers what
   the try comes to (`blocks_give_their_try`, ../necessary/Explanation.v),
   on the results a program can give. *)
let gives_its_try b =
  match language.rule (language.block_question b) with
  | Attempt (_, k) -> List.for_all (fun r -> k r = Ret r) [ Ok 0; Ok 3; Refused 0; Refused 1; TakenBack ]
  | _ -> true

(* `refused_exactly_where_its_work_refused`: a block that ends, in any
   end, running or explaining, is refused exactly where the explaining run
   met in its own work a refusal returned (an action's, a required
   answer's, an equation's, its question's) or a conflict.
   `roots_stand_in_its_work`: each root of a block's explanation stands
   at places of the block's own runs. *)
let refused_exactly = tally "refused_exactly_where_its_work_refused"
let roots_stand_in_its_work = tally "roots_stand_in_its_work"
let () = add_run_end_check (fun () ->
  run_over := true;
  match !explaining_end with
  | None -> ()
  | Some e ->
      List.iter (fun b ->
          if gives_its_try b then begin
            let met = List.mem b !work_refused || kept_of e b <> [] in
            List.iter (fun verdicts ->
                match List.assoc_opt b verdicts with
                | Some r ->
                    note refused_exactly (refusal r = met) (fun () ->
                        Printf.printf "  block %d ends %s, and its own work %s\n" b
                          (if refusal r then "refused" else "answering")
                          (if met then "refused or met a conflict" else "met nothing"); show_state e)
                | None -> ()) (e.verdicts :: !running_ends)
          end;
          List.iter (fun (Conflict (_, from)) ->
              note roots_stand_in_its_work
                (List.for_all (fun p -> p = None || List.mem (b, p) !places_run) (places_of from))
                (fun () -> Printf.printf "  a root of block %d stands where no run of it stands:\n" b; show_state e))
            (roots_of e b)) !blocks)
