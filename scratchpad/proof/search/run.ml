(* The search's run: every named program, then the drawn ones, then the
   table of the statements and the gate of the set. It comes last, after
   holes.ml and every checks_<track>.ml, so that every check is
   registered. *)
open Holes

let () =
  let prefix = if Array.length Sys.argv > 1 then Sys.argv.(1) else "" in
  let chosen = List.filter (fun (_, (n, _, _)) -> String.length n >= String.length prefix && String.sub n 0 (String.length prefix) = prefix) programs in
  List.iter check chosen;
  let draws = try int_of_string (Sys.getenv "DRAWS") with Not_found -> if prefix = "" then 200 else 0 in
  let st = Random.State.make [| (try int_of_string (Sys.getenv "SEED") with Not_found -> 7) |] in
  let saved = !cap in
  cap := min !cap 20_000;
  checking := false;
  for i = 1 to draws do check (random_program st i) done;
  cap := saved;
  Printf.printf "%d programs, %d drawn: %d failures, %d cut short, %d states ill formed; %d states, %d pairs checked for local confluence\n"
    (List.length chosen) draws !failures !cut_short !ill_formed !total_states !total_pairs;
  Printf.printf "%-34s %10s %10s %10s %8s %12s\n" "statement" "ran" "premises" "held" "broken" "Mwords";
  List.iter (fun (n, t) -> Printf.printf "%-34s %10d %10d %10d %8d %12.0f\n" n t.ran t.met t.held (t.met - t.held) (t.words /. 1e6))
    (List.sort compare (Hashtbl.fold (fun n t acc -> (n, t) :: acc) tallies []));
  if prefix = "" && checks_wanted then check_the_set ()
