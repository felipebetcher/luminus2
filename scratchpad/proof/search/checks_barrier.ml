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
