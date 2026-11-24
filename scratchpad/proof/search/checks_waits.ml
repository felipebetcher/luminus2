(* The waits track's checks of the search. *)
open Engine
open Holes

(* Layer 2: a read of a hole sees the closure alone
   (`reads_see_the_closure`), on two views of one closure: the state's and
   the state with every list reversed. Views of one closure held by other
   equations are not reached. *)
let reads_see_the_closure = tally "reads_see_the_closure (every list reversed)"
let closure_check s =
  let r = reversed s in
  List.iter (fun h -> List.iter (fun x ->
      List.iter (fun g ->
          note reads_see_the_closure
            (class_head language s g.gid x = class_head language r g.gid x
             && settled_value language s g.gid x = settled_value language r g.gid x)
            (fun () -> Printf.printf "  ?%s in %s reads apart, reversed:\n" (hole_text x) (ints g.gid); show_state s))
        s.groups) h.made) s.groups
let () = add_state_check (fun s _ -> if s.faulted = None then closure_check s)
