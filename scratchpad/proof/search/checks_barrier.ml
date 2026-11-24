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
