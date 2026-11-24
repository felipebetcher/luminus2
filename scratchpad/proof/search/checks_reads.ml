(* The reads track's checks of the search: the lemma under
   `barrier_stays` that the decision's locality is, and the invariants of
   reached states its proof would rest on. *)
open Engine
open Holes

(* `decision_reads_kept` (../necessary/BarrierStays.v): a ready barrier, on
   any state of its program that keeps what its decision read, still
   decides, and decides alike inside it. Each barrier's decision is kept
   with its state, and checked once the program has run against every
   state the program reaches, the steps beside it among them. Broken on
   purpose, the second decision loses a task inside the barrier, or the
   barrier's own group. *)
let decision_reads_kept = tally "decision_reads_kept"
let barriers : (state * int list * state) list ref = ref []
let program_states : state list ref = ref []
let check_decisions_read () =
  List.iter (fun (s, g, mine) ->
      List.iter (fun s2 ->
          if s2 != s && s2.faulted = None && fault_now language s2 = None && find_group s2 g <> None
             && not (failed_at s2 g) && reads_kept s s2 g then begin
            let theirs = if ready_barrier language s2 g then Option.map (step_ends language) (decision s2 g) else None in
            let theirs = if not (breaking "decision_reads_kept") then theirs else Option.map (fun st ->
                match List.partition (fun t -> within st t.group_of g) st.tasks with
                | _ :: kept, rest -> { st with tasks = kept @ rest }
                | [], _ -> { st with groups = List.filter (fun h -> h.gid <> g) st.groups }) theirs in
            note decision_reads_kept (match theirs with Some t2 -> inside_key mine g = inside_key t2 g | None -> false) (fun () ->
                Printf.printf "  group %s, a barrier in:\n" (ints g); show_state s;
                Printf.printf "  in a state that keeps what it read:\n"; show_state s2;
                match theirs with
                | Some t2 -> Printf.printf "  decides otherwise:\n"; show_state t2
                | None -> Printf.printf "  decides nothing\n")
          end) !program_states) !barriers

(* What a barrier's decision reads stays apart from other blocks', in
   every state: no task runs in Root; no group of another block lies
   inside a group's frame; a block that has left holds no group. Broken on
   purpose: a task moved to Root; a group of block 99 opened inside the
   first group of a block; a verdict written for the first block that
   holds a group. *)
let block_of_kind = function OfBlock b | Try b -> Some b | _ -> None
let block_around_of s g =
  List.find_map (fun y -> match find_group s y with Some h -> block_of_kind h.kind_of_group | None -> None) (chain s g)
let no_task_in_root = tally "no task in Root"
let blocks_apart = tally "no other block's group inside a frame"
let left_holds_no_group = tally "a block that has left holds no group"
let invariants s =
  let first_block = List.find_opt (fun h -> block_of_kind h.kind_of_group <> None) s.groups in
  let s1 = match s.tasks with
    | t :: rest when breaking "no task in Root" -> { s with tasks = { t with group_of = [] } :: rest } | _ -> s in
  note no_task_in_root (List.for_all (fun t -> t.group_of <> []) s1.tasks) (fun () -> show_state s1);
  let s2 = match first_block with
    | Some h when breaking "no other block's group inside a frame" ->
        { s with groups = { h with gid = 77 :: h.gid; up = h.gid; kind_of_group = OfBlock 99 } :: s.groups }
    | _ -> s in
  note blocks_apart (List.for_all (fun h ->
      h.gid = [] ||
      let frame = frame_of s2 h.gid and b = block_around_of s2 h.gid in
      List.for_all (fun k -> match block_of_kind k.kind_of_group with
          | Some b' -> not (within s2 k.gid frame) || Some b' = b
          | None -> true) s2.groups) s2.groups) (fun () -> show_state s2);
  let s3 = match first_block with
    | Some h when breaking "a block that has left holds no group" ->
        (match block_of_kind h.kind_of_group with Some b -> { s with verdicts = (b, TakenBack) :: s.verdicts } | None -> s)
    | _ -> s in
  note left_holds_no_group (List.for_all (fun (b, _) ->
      not (List.exists (fun h -> block_of_kind h.kind_of_group = Some b) s3.groups)) s3.verdicts) (fun () -> show_state s3)

(* `alike_steps_alike_barrier` (../necessary/AlikeBarrier.v): a barrier's
   decision, where it is a step of a running state (no fault holds), the
   state alike to it decides alike. On every
   barrier's decision, the state with every list reversed decides the
   same, up to what a fingerprint reads as one; broken on purpose, the
   reversed decision loses a task inside the barrier. With PAIRS set, at
   the end of each run, each barrier's decision on a running state
   against every running state of the program `alike_b` takes as alike to
   it, both ways: some state that one runs to is alike to the decision's
   end. *)
let barrier_reversed = tally "alike_steps_alike_barrier (every list reversed)"
let barrier_pairs = tally "alike_steps_alike_barrier (pairs of states reached)"
let print_of s = fingerprint (without_equations (normal_aside s))
let barrier_reversed_check s g mine =
  let r = reversed s in
  let theirs = if ready_barrier language r g then Option.map (step_ends language) (decision r g) else None in
  let theirs = if not (breaking "alike_steps_alike_barrier") then theirs else Option.map (fun st ->
      match List.partition (fun t -> within st t.group_of g) st.tasks with
      | _ :: kept, rest -> { st with tasks = kept @ rest }
      | [], _ -> { st with groups = List.filter (fun h -> h.gid <> g) st.groups }) theirs in
  note barrier_reversed (match theirs with Some t -> print_of t = print_of mine | None -> false) (fun () ->
      Printf.printf "  group %s, a barrier in:\n" (ints g); show_state s;
      match theirs with Some t -> Printf.printf "  reversed, decides:\n"; show_state t | None -> Printf.printf "  reversed, decides nothing\n")
let check_barrier_pairs () =
  let both a b = alike_b language same a b && alike_b language same b a in
  let key s = ms (List.sort compare (List.filter_map (fun h ->
      if failed_above s h.gid then None else Some (h.gid, ms h.kind_of_group)) s.groups), List.sort compare s.verdicts) in
  let states = List.filter (fun s -> s.faulted = None && s.mode_of = Running) !program_states in
  let reach s =
    let seen = Hashtbl.create 64 in
    let rec go acc = function
      | [] -> acc
      | x :: rest -> let k = fingerprint x in
          if Hashtbl.mem seen k then go acc rest else (Hashtbl.add seen k (); go (x :: acc) (steps language x @ rest)) in
    go [] [ s ] in
  List.iter (fun (s1, g, mine) -> if s1.mode_of = Running && fault_now language s1 = None then
      let k = key s1 and p1 = fingerprint s1 in
      List.iter (fun s2 ->
          if s2 != s1 && key s2 = k && fingerprint s2 <> p1 && both s1 s2 then
            note barrier_pairs (List.exists (both mine) (reach s2)) (fun () ->
                Printf.printf "  group %s, a barrier in:\n" (ints g); show_state s1; Printf.printf "  alike to it:\n"; show_state s2;
                Printf.printf "  its decision, which nothing the second runs to is alike to:\n"; show_state mine)) states) !barriers

let () =
  add_barrier_check (fun s g mine -> barriers := (s, g, mine) :: !barriers;
                                     if s.mode_of = Running && fault_now language s = None then barrier_reversed_check s g mine);
  add_state_check (fun s _ -> invariants s; program_states := s :: !program_states);
  add_explaining_check (fun s -> invariants s; program_states := s :: !program_states);
  add_run_end_check (fun () ->
      measured "decision_reads_kept" check_decisions_read;
      if Sys.getenv_opt "PAIRS" <> None then measured "alike_steps_alike_barrier (pairs of states reached)" check_barrier_pairs;
      barriers := []; program_states := [])
