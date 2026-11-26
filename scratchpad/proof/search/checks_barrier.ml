(* The barrier track's checks of the search. *)
open Engine
open Holes

(* Layer 1: a freeze its group no longer reads is a fault the state
   holds (`frozen_stays`). *)
let frozen_stays = tally "frozen_stays"
let frozen_check s =
  List.iter (fun h -> List.iter (fun (x, v) ->
      if frozen_now language s h.gid x <> Some v then
        note frozen_stays (fault_now language s <> None) (fun () ->
            Printf.printf "  a freeze of %s moved, and no fault:\n" (ints h.gid); show_state s)) h.frozen) s.groups
let () = add_state_check (fun s _ -> if s.faulted = None then frozen_check s)

(* Layer 2: nothing of a barrier's block steps beside it
   (`block_still_beside_barrier`, ../necessary/BarrierStays.v): where a
   barrier has its decision, a task outside it whose chain meets the
   barrier's below Root cannot step, and a group of its block neither
   inside it nor around it has no decision. So every step beside a
   barrier's decision is another block's. *)
let block_still = tally "block_still_beside_barrier"
let apart s x g = List.for_all (fun y -> y = [] || not (within s g y)) (chain s x)
let block_still_at s g =
  List.for_all (fun (i, t) -> within s t.group_of g || apart s t.group_of g || step_task language s i t = None)
    (List.mapi (fun i t -> (i, t)) s.tasks)
  && List.for_all (fun h -> within s h.gid g || within s g h.gid || apart s h.gid g || decision s h.gid = None) s.groups
let () = add_state_check (fun s _ ->
  if s.faulted = None then
    List.iter (fun h ->
        let g = h.gid in
        if own_step language s g = None && decision s g <> None then
          note block_still (block_still_at s g) (fun () ->
              Printf.printf "  group %s, a barrier, beside a step of its own block in:\n" (ints g); show_state s))
      s.groups)

(* Layer 2: a barrier with a read of a class that holds a value inside it
   answers it before it takes a choice (`reads_of_a_value_first`). *)
let reads_of_a_value_first = tally "reads_of_a_value_first"
let () = add_barrier_check (fun s g mine ->
  if reads_first language s g then
    note reads_of_a_value_first (List.length mine.choices = List.length s.choices) (fun () ->
        Printf.printf "  group %s took a choice with a read of a value inside it:\n" (ints g); show_state s))

(* Layer 2: a barrier answers a frame "not known" only in its turn: no
   read of a value left, and no choice before the frame's action posted
   inside it (`frames_cut_in_order`). *)
let frames_cut_in_order = tally "frames_cut_in_order"
let () = add_barrier_check (fun s g mine ->
  List.iteri (fun i t ->
      if within s t.group_of g then
        match staged language t with
        | Some a ->
            (match cut s i a with
             | Some r when fingerprint (step_ends language r) = fingerprint mine ->
                 note frames_cut_in_order
                   (not (reads_first language s g)
                    && List.for_all (fun (c, b) -> not (within s c g) || not (choice_before language b a)) s.choices)
                   (fun () -> Printf.printf "  group %s cut a frame out of its turn:\n" (ints g); show_state s)
             | _ -> ())
        | None -> ()) s.tasks)

(* Layer 3: a trial is kept only once no read of a value is left inside
   it (`trial_kept_after_its_reads`). *)
let trial_kept_after_its_reads = tally "trial_kept_after_its_reads"
let () = add_state_check (fun s _ ->
  if s.faulted = None then
    List.iter (fun h ->
        match h.kind_of_group, h.main with
        | Trial _, Some (Answered (Ok v)) ->
            (match own_step language s h.gid with
             | Some r when fingerprint r = fingerprint (keep language s h.gid v) ->
                 note trial_kept_after_its_reads (not (reads_first language s h.gid)) (fun () ->
                     Printf.printf "  trial %s kept with a read of a value inside it:\n" (ints h.gid); show_state s)
             | _ -> ())
        | _ -> ()) s.groups)

(* Layer 3: a trial of a choice held to the end names no hole for its
   cause (`held_trial_leaves_no_cause`). *)
let held_trial_leaves_no_cause = tally "held_trial_leaves_no_cause"
let () = add_state_check (fun s _ ->
  List.iter (fun h ->
      match h.kind_of_group with
      | Trial a when language.holds_to_end a ->
          note held_trial_leaves_no_cause (h.for_hole = None) (fun () ->
              Printf.printf "  trial %s, held to the end, names a hole for its cause:\n" (ints h.gid); show_state s)
      | _ -> ()) s.groups)

(* Layer 4: a stuck group and a choice that found no answer carry the
   place of what met them (`conflicts_placed`). *)
let conflicts_placed = tally "conflicts_placed"
let () = add_explaining_check (fun s ->
  if s.faulted = None && steps language s = [] then
    List.iter (fun b ->
        List.iter (fun (Conflict (w, from)) ->
            match w with
            | Stuck _ | Unanswered _ ->
                note conflicts_placed (List.exists (function FromRun _ -> true | _ -> false) from) (fun () ->
                    Printf.printf "  block %d keeps a conflict of no place:\n" b; show_state s)
            | _ -> ())
          (explanation_of language s b))
      !blocks)
