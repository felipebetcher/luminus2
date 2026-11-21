(* The protocols of `../waiting-and-threads.md` on threads, every
   interleaving, against Machine.v's semantics.

   One engine of spaces and tasks, a small Machine.v: a block's frame B,
   attempts, trials (opened by the settler, taking what is in their
   frame, given back where they fail), rounds (a question that assumes
   itself: run again where its answer moves, kept as its rule answers
   where it does not), checks beside their maker, `Asks` with its join,
   facts read whole (frozen by a settled space; a write that moves a
   frozen fact is the fault), conflicts, and stuck spaces refused. Facts
   join by the greatest value, in layers: a read joins the layers from
   its space out, but those a round keeps provisional. A tell stands on
   a fact made in its frame (C1); elsewhere it is an ask. Left out: items
   of a later stage chosen by place, other blocks, a join that refuses
   (a conflict is a step of its own), and names of holes (a fact is
   named by the space that makes it, and a program names only facts made
   around it).

   The engine runs under two schedulers:
   - the reference: every task step and every step of a settled space
     (found by a scan) atomic, in every order, every ask running its
     rule. This is Machine.v's run with any `pick`.
   - the protocol: WORKERS threads and one settler. A step of a task or
     of a space takes the locks of the facts it reads slowly or writes;
     each count change, push and unlock after it is a step of its own, so
     another thread may act between any two. Each space counts its active
     tasks: a task that can step, or that waits on a run, in every space
     around it; one blocked on a fact in the spaces from its own out to
     the first whose frame made the fact (`choosing.rs`, `active_in`). The
     settler steps a space only where its count is 0 and no space inside
     has 0 but a round that defers. The memory: a question open on the
     asker's frames answers at once; a record that holds where it is
     asked is taken (each read, each question asked and each tell
     checked where taken, the tells told again); else, where another task
     runs the question and can step now, the asker waits for that run,
     let go once the run ends or its task cannot step; else it runs the
     question itself.

   What is checked, on every system:
   - `false settle`: wherever the settler steps a space, Machine.v's
     `settled` holds of it, by a scan;
   - at every end: no task left that can step or that waits on a run (no
     deadlock), no task blocked on a fact whose value meets it (no lost
     wake), every count what a scan finds;
   - no cycle of steps (no livelock);
   - `ending`: every ending of the protocol is an ending of the
     reference: the block's verdict, its facts, the results of each task
     that finished, or the fault;
   - the reference itself ends alike in every order, but where a fault
     follows the order.

   Variants that must fail (VARIANT=...):
   - unlocked_read: a reader registers without the fact's lock;
   - end_first: a teller whose tell is its last step uncounts itself
     before it counts the task it woke;
   - any_owner: an asker waits on a run whose task cannot step;
   - no_check: a record is taken without checking what it read;
   - text_stepping: "stepping" is "not blocked on a fact and not waiting
     on a run", so an asker may wait on a task that waits to open a
     trial, for its attempt, or on its `Asks`;
   - runwait_uncounted: a task waiting on a run is counted nowhere;
   - leave_blocked: a failed attempt's tasks that cannot step stay
     counted until they step, as its running tasks do;
   - keep_no_wake: a space kept joins its layer into the one around
     without waking what waits there;
   - late_publish: a new space's count is set by the opener's later
     micro steps, after the space can be seen.

   ./run.sh named                 the systems written by hand
   ./run.sh SEED COUNT [nested]   COUNT systems drawn from SEED, each in
                                  every interleaving; nested: each with an
                                  attempt inside a trial inside the block
   ./run.sh faults SEED COUNT     systems aimed at a fault: where some
                                  order faults, whether every order that
                                  takes conflicts last does
   WORKERS (3) threads; CAP (2,000,000) states for one system. *)

let variant = try Sys.getenv "VARIANT" with Not_found -> ""
let is v = variant = v
let workers = try int_of_string (Sys.getenv "WORKERS") with _ -> 3
let cap = try int_of_string (Sys.getenv "CAP") with _ -> 2_000_000

(* ------------------------------------------------------------ the language *)

type op =
  | Tell of int * int                   (* a fact, a value *)
  | Read of int * int                   (* at least a value *)
  | Whole of int                        (* a fact read whole *)
  | Fail                                (* a tell the join refuses *)
  | Ask of int                          (* a question; its rule runs on the asker's frames *)
  | Asks of int list                    (* several, each a task beside the asker *)
  | Spawn of op list                    (* a check: a task beside its maker *)
  | Attempt of int * op list            (* a space's label, its body *)
  | Trial of int * op list              (* an attempt of a later stage *)
  | Round of int * int                  (* a space's label, the question that assumes itself *)

(* Facts: each made by the space of a label (0 is B), some read whole. *)
type system = { main : op list; rules : op list array; makers : int array; wholes : bool array }

let rec show_op = function
  | Tell (f, v) -> Printf.sprintf "tell f%d %d" f v
  | Read (f, v) -> Printf.sprintf "read f%d %d" f v
  | Whole f -> Printf.sprintf "whole f%d" f
  | Fail -> "fail"
  | Ask q -> Printf.sprintf "ask q%d" q
  | Asks qs -> "asks [" ^ String.concat " " (List.map (Printf.sprintf "q%d") qs) ^ "]"
  | Spawn b -> "check {" ^ show_prog b ^ "}"
  | Attempt (l, b) -> Printf.sprintf "attempt%d {%s}" l (show_prog b)
  | Trial (l, b) -> Printf.sprintf "trial%d {%s}" l (show_prog b)
  | Round (l, q) -> Printf.sprintf "round%d q%d" l q
and show_prog p = String.concat "; " (List.map show_op p)
let show_system s =
  Printf.sprintf "B {%s}%s; facts %s" (show_prog s.main)
    (String.concat "" (Array.to_list (Array.mapi (fun q r -> if r = [] then "" else Printf.sprintf "; q%d {%s}" q (show_prog r)) s.rules)))
    (String.concat " " (Array.to_list (Array.mapi (fun f l -> Printf.sprintf "f%d@%d%s" f l (if s.wholes.(f) then "whole" else "")) s.makers)))

(* Programs by number, so that a state holds no closure. *)
let progs : op array list ref = ref []
let prog_table : (op list, int) Hashtbl.t = Hashtbl.create 64
let prog_arr = ref [||]
let pid p = match Hashtbl.find_opt prog_table p with
  | Some i -> i
  | None -> let i = Hashtbl.length prog_table in Hashtbl.add prog_table p i; prog_arr := Array.append !prog_arr [| Array.of_list p |]; i
let code i = !prog_arr.(i)

(* ------------------------------------------------------------ the state *)

type res = RRead | RWhole of int | RAsk of res list | RItself | ROk | RNo | RAsks of res list list
type event = EAtLeast of int * int | EAsk of int * bool | ETell of int * int
(* A frame: the question its run answers (-1 for a task's own), the
   program and where it is, what the run noted (None once it did what
   no record keeps), its results so far, latest first. *)
type frame = { key : int; prog : int; pc : int; recd : event list option; res : res list }
(* A body answers the space it is the body of; a question of `Asks`
   fills its asker's slot. *)
type role = Body of int | Check | Question of int * int | RoundRule
type status =
  | Ready | Woken | Running
  | Blocked of int * int                (* a fact, the value it waits for *)
  | BlockedWhole of int
  | Opener | Waiter of int | RunWait of int * int (* the question, the task running it *)
  | Parked | Answering | Done | Dead
(* A task: its space, its frames (innermost first), the questions open
   below them (its maker's), the spaces it is counted in. *)
type task = { space : int; stack : frame list; base : int list; status : status; counted : int list; origin : int;
              role : role; join : res list option list }
type kind = Frame | Trial_ | Round_ of int * int (* the question, what it assumes *)
type space = { label : int; kind : kind; up : int; layer : (int * int) list; made : int list; main : bool;
               frozen : (int * int) list; waiter : int; failed : bool; dead : bool; count : int;
               saved : ((int * task) list * (int * space) list) option }
(* What follows a step, each a step of its own: a count changed, a task
   pushed, a lock let go, the tasks waiting on a task's runs let go (all,
   or those of one question), the thread taking no more of its task; a
   blocked task of a failed attempt dropped. *)
type micro = Inc of int | Dec of int | Push of int | Unlock of int | Release of int | ReleaseRun of int * int | Idle
           | DropBlocked of int
type phase = Start | Locking of int | Registering
type worker = Free | Busy of int * phase * micro list
type ending = Answered of (int * int) list * (int * res list) list | Refused | Faulted
(* A lock holds the task that took it, or -2 for the settler, so that
   threads are interchangeable. *)
type state = { spaces : space array; tasks : task array; records : (int * (event list * res list)) list;
               inflight : (int * int) list; locks : int array; threads : worker array; settler : micro list option;
               ended : ending option }

let sys = ref { main = []; rules = [||]; makers = [||]; wholes = [||] }
(* Which kinds of step a system reached, for the count of each over a sweep. *)
let reached : (string, unit) Hashtbl.t = Hashtbl.create 16
let met kind = Hashtbl.replace reached kind ()

let set a i x = let b = Array.copy a in b.(i) <- x; b
let push_arr a x = Array.append a [| x |]
let set_task st i t = { st with tasks = set st.tasks i t }
let set_space st i s = { st with spaces = set st.spaces i s }
let tk st i = st.tasks.(i)
let sp st i = st.spaces.(i)
let all_tasks st = List.init (Array.length st.tasks) Fun.id
let find_index p l = let rec go k = function [] -> None | x :: r -> if p x then Some k else go (k + 1) r in go 0 l

(* ------------------------------------------------------------ spaces *)

let rec chain st s = if s < 0 then [] else s :: chain st (sp st s).up
let within st x g = List.mem g (chain st x)
let strictly st x g = x <> g && within st x g
let through st s = match (sp st s).kind with Trial_ | Round_ _ -> true | Frame -> false
let is_round st s = match (sp st s).kind with Round_ _ -> true | _ -> false
let frame_of st s = List.find (fun h -> not (through st h)) (chain st s)
let to_frame st s = let rec go = function [] -> [] | h :: r -> if through st h then h :: go r else [ h ] in go (chain st s)
let attempt_of st s = List.find (fun h -> not (is_round st h)) (chain st s)
let round_around st h = List.find_opt (is_round st) (chain st h)
let alive st s = not (List.exists (fun h -> (sp st h).dead || (sp st h).failed) (chain st s))
let live_spaces st = List.filter (fun i -> alive st i) (List.init (Array.length st.spaces) Fun.id)

let made_inside st x f = List.exists (fun i -> List.mem f (sp st i).made && within st i x) (live_spaces st)
let made_here st s f = List.exists (fun h -> List.mem f (sp st h).made) (to_frame st s)

(* What [s] sees of [f]: the layers from it out, but those a round keeps
   provisional. *)
let held st s f =
  List.fold_left (fun acc h ->
      let seen = match round_around st h with Some r -> made_inside st r f | None -> true in
      if not seen then acc else match List.assoc_opt f (sp st h).layer, acc with
        | Some v, Some w -> Some (max v w) | Some v, None -> Some v | None, a -> a) None (chain st s)
let at_least st s f v = match held st s f with Some w -> w >= v | None -> false
let held_whole st s f = match held st s f with Some v -> v | None -> 0

(* ------------------------------------------------------------ counts *)

(* The spaces a task is active in. *)
let wanted st t =
  if not (alive st t.space) then [] else
  match t.status with
  | RunWait _ when is "runwait_uncounted" -> []
  | Ready | Woken | Running | RunWait _ -> chain st t.space
  | Blocked (f, _) | BlockedWhole f ->
      let rec go = function [] -> [] | h :: r -> if made_inside st (frame_of st h) f then [] else h :: go r in
      go (chain st t.space)
  | _ -> []

(* The task counted for its status now: increments first. *)
let recount st i =
  let t = tk st i in
  let now = wanted st t in
  let inc = List.filter (fun s -> not (List.mem s t.counted)) now and dec = List.filter (fun s -> not (List.mem s now)) t.counted in
  (set_task st i { t with counted = now }, List.map (fun s -> Inc s) inc @ List.map (fun s -> Dec s) dec)

let bump st s d = set_space st s { (sp st s) with count = (sp st s).count + d }
(* Counts of a space no other thread sees yet are set before it is
   published. *)
let publish st n ms =
  if is "late_publish" then (st, ms) else
  let st = List.fold_left (fun st m -> match m with Inc s when s = n -> bump st s 1 | _ -> st) st ms in
  (st, List.filter (fun m -> m <> Inc n) ms)

(* ------------------------------------------------------------ stepping, by a scan *)

let held_by_thread st i = Array.exists (function Busy (j, _, _) -> j = i | Free -> false) st.threads
let can_step st i =
  let t = tk st i in
  match t.status with
  | Ready | Woken | Running | RunWait _ -> true
  | Blocked (f, v) -> at_least st t.space f v
  | _ -> false
(* Whether another task may wait for a run of [o]'s. *)
let stepping st o =
  let t = tk st o in
  alive st t.space &&
  (if is "text_stepping" then (match t.status with Blocked _ | BlockedWhole _ | RunWait _ | Done | Dead -> false | _ -> true)
   else match t.status with Ready | Woken | Running -> true | _ -> false)
let stops i = if is "text_stepping" then [] else [ Release i ]

let tasks_within st g =
  List.filter (fun i -> let t = tk st i in t.status <> Dead && t.status <> Done && alive st t.space && within st t.space g) (all_tasks st)

(* Machine.v's `stable_in`: nothing inside [g] can step (a task in a
   thread's hands mid-step is running), and every task blocked inside
   waits on a fact made inside [home]. *)
let stable_in st g home =
  List.for_all (fun i ->
      not (can_step st i) &&
      (match (tk st i).status with Blocked (f, _) | BlockedWhole f -> made_inside st home f | _ -> true)) (tasks_within st g)
let stable st g = stable_in st g (frame_of st g)
let inner st g = List.filter (fun h -> strictly st h g) (live_spaces st)
let throws st g = match (sp st g).kind with Round_ (_, x) -> (sp st g).main && max x 1 <> x | _ -> false
let deferring st h =
  match (sp st h).kind with
  | Round_ _ -> (not (sp st h).main) || (throws st h && not (stable_in st h h && List.for_all (fun x -> not (stable st x)) (inner st h)))
  | _ -> false
let settled st g = stable st g && List.for_all (fun h -> not (stable st h) || deferring st h) (inner st g)

(* ------------------------------------------------------------ writes *)

(* The facts the step being taken writes: they are locked by whoever
   takes it. *)
let written : int list ref = ref []

let advance t r = match t.stack with fr :: rest -> { t with stack = { fr with pc = fr.pc + 1; res = r :: fr.res } :: rest } | [] -> t
let note_all t ev = { t with stack = List.map (fun fr -> if fr.key >= 0 then { fr with recd = Option.map (fun e -> ev :: e) fr.recd } else fr) t.stack }
let spoil t = { t with stack = List.map (fun fr -> if fr.key >= 0 then { fr with recd = None } else fr) t.stack }
let keys_of t = List.filter (fun k -> k >= 0) (List.map (fun fr -> fr.key) t.stack) @ t.base
(* Each run on the frames that [k] is asked outside of notes whether [k]
   was open below it. *)
let note_ask t k =
  let rec go above = function
    | [] -> []
    | fr :: rest ->
        let above = fr.key :: above in
        let below = List.mem k (List.map (fun f -> f.key) rest) || List.mem k t.base in
        let fr = if fr.key >= 0 && not (List.mem k above) then { fr with recd = Option.map (fun e -> EAsk (k, below) :: e) fr.recd } else fr in
        fr :: go above rest in
  { t with stack = go [] t.stack }
let current_op t = let fr = List.hd t.stack in (code fr.prog).(fr.pc)

(* After a write: tasks blocked on [f] whose view now meets them go on;
   a frozen fact whose freezer now sees it moved is the fault. *)
let wake st f =
  let woken = List.filter (fun i -> let t = tk st i in match t.status with
      | Blocked (g, v) -> g = f && alive st t.space && at_least st t.space f v | _ -> false) (all_tasks st) in
  List.fold_left (fun (st, ms) i ->
      let t = tk st i in
      let ev, r = match current_op t with Read (f, v) -> (EAtLeast (f, v), RRead) | Tell (f, v) -> (ETell (f, v), ROk) | _ -> assert false in
      let st = set_task st i (note_all (advance { t with status = Woken } r) ev) in
      let st, cs = recount st i in
      (st, ms @ cs @ [ Push i ])) (st, []) woken
let moved st = List.exists (fun i -> List.exists (fun (f, v) -> held_whole st i f <> v) (sp st i).frozen) (live_spaces st)
let write st s f v =
  written := f :: !written;
  let x = sp st s in
  let nv = match List.assoc_opt f x.layer with Some o -> max o v | None -> v in
  let st = set_space st s { x with layer = List.sort compare ((f, nv) :: List.remove_assoc f x.layer) } in
  if moved st then (met "fault"; ({ st with ended = Some Faulted }, [])) else wake st f

(* ------------------------------------------------------------ tasks made *)

let new_task st t = let st = { st with tasks = push_arr st.tasks t } in (st, Array.length st.tasks - 1)
let new_space st s = let st = { st with spaces = push_arr st.spaces s } in (st, Array.length st.spaces - 1)
let facts_of label = List.filter (fun f -> !sys.makers.(f) = label) (List.init (Array.length !sys.makers) Fun.id)
let fresh_space label kind up waiter =
  { label; kind; up; layer = []; made = facts_of label; main = false; frozen = []; waiter; failed = false; dead = false;
    count = 0; saved = None }
let task_of space prog role origin key base =
  { space; stack = [ { key; prog; pc = 0; recd = (if key >= 0 then Some [] else None); res = [] } ]; base;
    status = Woken; counted = []; origin; role; join = [] }
let start_task st t = let st, i = new_task st t in let st, cs = recount st i in (st, i, cs @ [ Push i ])

(* ------------------------------------------------------------ a space ends *)

(* The waiter of [g] goes on with [r]. *)
let resume st g r =
  let w = (sp st g).waiter in
  if w < 0 || (tk st w).status <> Waiter g then (st, []) else
  let st = set_task st w (advance { (tk st w) with status = Woken } r) in
  let st, cs = recount st w in (st, cs @ [ Push w ])

(* The tasks inside [g], dropped and uncounted; the runs they own let go. *)
let drop_tasks st g =
  List.fold_left (fun (st, ms) i ->
      let t = tk st i in
      (set_task st i { t with status = Dead; counted = [] }, ms @ List.map (fun s -> Dec s) t.counted @ [ Release i ]))
    (st, []) (List.filter (fun i -> let t = tk st i in t.status <> Dead && within st t.space g) (all_tasks st))
let kill_spaces st g = { st with spaces = Array.mapi (fun i s -> if within st i g then { s with dead = true } else s) st.spaces }

(* A trial dropped gives its frame back what it took, as fresh copies, so
   that no thread still holding a task of the trial meets them. Their
   counts are set before anything else sees them. *)
let restore st g =
  match (sp st g).saved with
  | None -> st
  | Some (ts, ss) ->
      let sbase = Array.length st.spaces and tbase = Array.length st.tasks in
      let map_s x = match find_index (fun (o, _) -> o = x) ss with Some k -> sbase + k | None -> x in
      let map_t x = match find_index (fun (o, _) -> o = x) ts with Some k -> tbase + k | None -> x in
      let st = List.fold_left (fun st (_, (s : space)) ->
          fst (new_space st { s with up = map_s s.up; waiter = map_t s.waiter; count = 0 })) st ss in
      let st = List.fold_left (fun st (_, t) ->
          let status = match t.status with Waiter s -> Waiter (map_s s) | RunWait (q, o) -> RunWait (q, map_t o) | s -> s in
          let role = match t.role with Body s -> Body (map_s s) | Question (a, k) -> Question (map_t a, k) | r -> r in
          fst (new_task st { t with space = map_s t.space; status; role; counted = [] })) st ts in
      List.fold_left (fun st k ->
          let i = tbase + k in
          let st, cs = recount st i in
          List.fold_left (fun st m -> match m with Inc s -> bump st s 1 | Dec s -> bump st s (-1) | _ -> st) st cs)
        st (List.init (List.length ts) Fun.id)

let drop st g =
  let st, ms = drop_tasks st g in
  let st = kill_spaces st g in
  let st = restore st g in
  let st, ms2 = resume st g RNo in
  (st, ms @ ms2)

(* [g]'s layer joined into the space around, its cells there, what is in
   it moved there; a body a trial took answers once it is back. *)
let join_up st g =
  let s = sp st g in
  let u = s.up in
  let st = set_space st u { (sp st u) with made = s.made @ (sp st u).made } in
  let st, ms = List.fold_left (fun (st, ms) (f, v) ->
      if st.ended <> None then (st, ms) else let st, cs = write st u f v in (st, if is "keep_no_wake" then ms else ms @ cs)) (st, []) s.layer in
  let st = { st with tasks = Array.map (fun t -> if t.space = g then { t with space = u } else t) st.tasks;
                     spaces = Array.map (fun x -> if x.up = g then { x with up = u } else x) st.spaces } in
  let st = set_space st g { (sp st g) with dead = true } in
  List.fold_left (fun (st, ms) i ->
      let t = tk st i in
      if t.space <> u || t.status = Dead || t.status = Done then (st, ms)
      else if t.status = Answering && t.role = Body u then (set_space (set_task st i { t with status = Done }) u { (sp st u) with main = true }, ms)
      else let st, cs = recount st i in (st, ms @ cs)) (st, ms) (all_tasks st)

let keep st g = let st, ms = join_up st g in if st.ended <> None then (st, ms) else let st, ms2 = resume st g ROk in (st, ms @ ms2)

(* ------------------------------------------------------------ a space's step *)

let results_within st g =
  List.sort compare (List.filter_map (fun t ->
      if t.status = Done && alive st t.space && within st t.space g then Some (t.origin, List.rev (List.nth t.stack (List.length t.stack - 1)).res)
      else None) (Array.to_list st.tasks))

(* A trial opens where its opener is, and takes what is there. *)
let open_trial st i label body =
  let t = tk st i in
  let x = t.space in
  let inside = List.filter (fun j -> j <> i && (let u = tk st j in u.status <> Dead && u.status <> Done && within st u.space x)) (all_tasks st) in
  let spaces_in = List.filter (fun j -> strictly st j x) (live_spaces st) in
  let saved = (List.map (fun j -> (j, tk st j)) inside, List.map (fun j -> (j, sp st j)) spaces_in) in
  let st, n = new_space st { (fresh_space label Trial_ x i) with saved = Some saved } in
  let st = set_task st i { t with status = Waiter n } in
  let st = { st with tasks = Array.mapi (fun j u -> if List.mem j inside && u.space = x then { u with space = n } else u) st.tasks;
                     spaces = Array.mapi (fun j s -> if List.mem j spaces_in && s.up = x then { s with up = n } else s) st.spaces } in
  let st, ms = List.fold_left (fun (st, ms) j -> let st, cs = recount st j in (st, ms @ cs)) (st, []) inside in
  let st, _, cs = start_task st (task_of n (pid body) (Body n) (100 + label) (-1) (keys_of t)) in
  let st, cs = publish st n cs in
  (st, ms @ cs)

let stuck_inside st g =
  if through st g then [ g ] else
  let ins = inner st g in
  let hidden h = List.exists (fun x -> through st x && strictly st h x) ins in
  let leaf h = through st h || not (List.exists (fun x -> strictly st x h) ins) in
  match List.filter (fun h -> leaf h && not (hidden h)) ins with [] -> [ g ] | l -> l

(* The step of a settled space, in Machine.v's order; None where it has
   none. *)
let space_step st g =
  let s = sp st g in
  if deferring st g then None else
  let openers = List.filter (fun i -> let t = tk st i in t.status = Opener && alive st t.space && attempt_of st t.space = g) (all_tasks st) in
  let label_of i = match current_op (tk st i) with Trial (l, b) -> (l, b) | _ -> assert false in
  match List.sort (fun a b -> compare (fst (label_of a), a) (fst (label_of b), b)) openers with
  | i :: _ -> let l, b = label_of i in met "open a trial"; Some (open_trial st i l b)
  | [] ->
      let freeze () =
        let readers = List.filter_map (fun i -> match (tk st i).status with BlockedWhole f when made_here st g f -> Some f | _ -> None)
            (tasks_within st g) in
        match List.sort (fun a b -> compare b a) readers with
        | [] -> None
        | f :: _ ->
            let v = held_whole st g f in
            met "freeze a fact read whole";
            let st = set_space st g { s with frozen = (f, v) :: s.frozen } in
            Some (List.fold_left (fun (st, ms) i -> match (tk st i).status with
                | BlockedWhole f' when f' = f ->
                    let st = set_task st i (advance { (tk st i) with status = Woken } (RWhole v)) in
                    let st, cs = recount st i in (st, ms @ cs @ [ Push i ])
                | _ -> (st, ms)) (st, []) (tasks_within st g)) in
      let refuse () = match freeze () with
        | Some x -> Some x
        | None ->
            let c = List.hd (List.sort (fun a b -> compare ((sp st a).label, a) ((sp st b).label, b)) (stuck_inside st g)) in
            met (if through st c then "refuse a stuck trial" else "refuse a stuck attempt or block");
            if c = 0 then Some ({ st with ended = Some Refused }, []) else Some (drop st c) in
      match s.kind with
      | Trial_ when s.main -> met "keep a trial"; Some (keep st g)
      | Round_ (q, _) when s.main ->
          (* run again from the joined answer, from nothing of the last *)
          met "run a round again";
          let st, ms = drop_tasks st g in
          let st = List.fold_left (fun st h -> set_space st h { (sp st h) with dead = true }) st (inner st g) in
          let st = set_space st g { (sp st g) with kind = Round_ (q, 1); main = false; layer = []; made = facts_of s.label } in
          let w = tk st s.waiter in
          let st, _, cs = start_task st (task_of g (pid !sys.rules.(q)) RoundRule (200 + s.label) q (keys_of w)) in
          Some (st, ms @ cs)
      | Round_ _ -> None
      | _ when s.main && tasks_within st g = [] && inner st g = [] ->
          if g = 0 then Some ({ st with ended = Some (Answered (s.layer, results_within st 0)) }, []) else (met "keep an attempt"; Some (keep st g))
      | _ -> refuse ()

(* ------------------------------------------------------------ a task's step *)

(* A conflict: the attempt around fails at once, the first mark wins. *)
let fail st i =
  let t = tk st i in
  let a = attempt_of st t.space in
  if a = 0 then ({ st with ended = Some Refused }, [])
  else if (sp st a).failed then (st, [])
  else begin
    met (if through st a then "a conflict fails a trial" else "a conflict fails an attempt");
    let st = set_space st a { (sp st a) with failed = true } in
    (* what waits inside is dropped by the failing thread; with
       leave_blocked it stays counted until it steps *)
    let parked = List.filter (fun j -> let u = tk st j in u.status <> Dead && u.status <> Done && within st u.space a &&
                                                   (match u.status with Ready | Woken | Running | RunWait _ -> false | _ -> true)) (all_tasks st) in
    let ms = if is "leave_blocked" then [] else List.map (fun j -> DropBlocked j) parked in
    let st = restore st a in
    let st, ms2 = resume st a RNo in
    (st, ms2 @ ms)
  end

(* A question's run has ended: its answer to the frame below, its record
   kept where nothing it did is outside what a record holds. *)
let end_run memo st i =
  let t = tk st i in
  match t.stack with
  | fr :: below :: rest ->
      let answer = List.rev fr.res in
      let t = { t with stack = { below with pc = below.pc + 1; res = RAsk answer :: below.res } :: rest } in
      let records = match fr.recd with
        | Some ev when memo && not (List.mem (fr.key, (ev, answer)) st.records) -> List.sort compare ((fr.key, (ev, answer)) :: st.records)
        | _ -> st.records in
      let inflight = List.filter (fun (q, o) -> not (q = fr.key && o = i)) st.inflight in
      ({ (set_task st i t) with records; inflight }, [ ReleaseRun (fr.key, i) ])
  | _ -> assert false

(* A task's own program has ended. *)
let end_task st i =
  let t = tk st i in
  let st = set_task st i { t with status = Done } in
  let st, own = recount st i in
  let g = t.space in
  match t.role with
  | Body b ->
      (* a body answers its space from the space itself; taken by a
         trial, it waits to be back *)
      if b = g then (set_space st g { (sp st g) with main = true }, own @ [ Idle ])
      else (set_task st i { (tk st i) with status = Answering }, own @ [ Idle ])
  | RoundRule ->
      (match (sp st g).kind with
       | Round_ (_, x) when max x 1 = x -> met "keep a round as its rule answers"; let st, ms = keep st g in (st, ms @ own @ [ Idle ])   (* kept as its rule answers *)
       | _ -> (set_space st g { (sp st g) with main = true }, own @ [ Idle ]))
  | Question (a, slot) ->
      let u = tk st a in
      if u.status <> Parked then (st, own @ [ Idle ]) else
      let answer = List.rev (List.nth t.stack (List.length t.stack - 1)).res in
      let join = List.mapi (fun k x -> if k = slot then Some answer else x) u.join in
      if List.for_all Option.is_some join then begin
        let st = set_task st a (advance { u with status = Woken; join = [] } (RAsks (List.map Option.get join))) in
        let st, cs = recount st a in
        (st, cs @ [ Push a ] @ own @ [ Idle ])
      end else (set_task st a { u with join }, own @ [ Idle ])
  | Check -> (st, own @ [ Idle ])

(* Whether a record holds where task [i] asks. *)
let record_holds st i (ev, _) =
  let t = tk st i in
  is "no_check" ||
  List.for_all (function
      | EAtLeast (f, v) -> at_least st t.space f v
      | EAsk (k, o) -> List.mem k (keys_of t) = o
      | ETell (f, v) -> made_here st t.space f || at_least st t.space f v) ev

type outcome = Step of state * micro list | Needs_lock of int | No_step

(* The step a task takes at its frame's [pc], atomic, with what follows
   it as micro steps. On threads a read that cannot answer at once, and a
   read whole, first take the fact's lock ([Needs_lock]). [memo] is the
   protocol's memory. *)
let task_step ~memo ~threads st i =
  let t = tk st i in
  if not (alive st t.space) then begin
    let st = set_task st i { t with status = Dead; counted = [] } in
    Step ({ st with inflight = List.filter (fun (_, o) -> o <> i) st.inflight }, List.map (fun s -> Dec s) t.counted @ [ Release i; Idle ])
  end else
  let fr = List.hd t.stack in
  let prog = code fr.prog in
  if fr.pc >= Array.length prog then
    (if fr.key >= 0 && List.length t.stack > 1 then let st, ms = end_run memo st i in Step (st, ms)
     else let st, ms = end_task st i in Step (st, ms))
  else
  let block st f v =
    let st = set_task st i { t with status = Blocked (f, v) } in
    let st, cs = recount st i in
    Step (st, cs @ [ Release i; Idle ]) in
  let parks st status =
    let st = set_task st i (spoil { (tk st i) with status }) in
    let st, own = recount st i in (st, own @ stops i @ [ Idle ]) in
  match prog.(fr.pc) with
  | Read (f, v) ->
      if at_least st t.space f v then Step (set_task st i (note_all (advance t RRead) (EAtLeast (f, v))), [])
      else if threads then Needs_lock f else block st f v
  | Tell (f, v) when not (made_here st t.space f) ->
      (* made outside the frame: an ask *)
      if at_least st t.space f v then Step (set_task st i (note_all (advance t ROk) (ETell (f, v))), [])
      else if threads then Needs_lock f else block st f v
  | Tell (f, v) ->
      let st = set_task st i (note_all (advance t ROk) (ETell (f, v))) in
      let st, ms = write st t.space f v in
      let last = match (tk st i).stack with [ fr ] -> fr.pc >= Array.length (code fr.prog) | _ -> false in
      if is "end_first" && last && t.role = Check && st.ended = None then begin
        let st = set_task st i { (tk st i) with status = Done } in
        let st, own = recount st i in
        Step (st, own @ ms @ [ Idle ])
      end else Step (st, ms)
  | Whole f ->
      if threads then Needs_lock f
      else let st = set_task st i (spoil { t with status = BlockedWhole f }) in
        let st, cs = recount st i in Step (st, cs @ [ Release i; Idle ])
  | Fail -> let st = set_task st i (spoil (advance t ROk)) in let st, ms = fail st i in Step (st, ms)
  | Ask q ->
      if List.mem q (keys_of t) then Step (set_task st i (advance (note_ask t q) RItself), []) else
      let taken = if memo then List.filter_map (fun (k, r) -> if k = q && record_holds st i r then Some r else None) st.records else [] in
      (match taken with
       | (ev, answer) :: _ ->
           (* the record done again: its tells told where it is taken *)
           met "take a record";
           let t' = List.fold_left (fun t e -> match e with EAsk (k, _) -> note_ask t k | e -> note_all t e) (note_ask t q) (List.rev ev) in
           let st = set_task st i (advance t' (RAsk answer)) in
           let st, ms = List.fold_left (fun (st, ms) e -> match e with
               | ETell (f, v) when made_here st t.space f && st.ended = None -> let st, cs = write st t.space f v in (st, ms @ cs)
               | _ -> (st, ms)) (st, []) (List.rev ev) in
           Step (st, ms)
       | [] ->
           match (if memo then List.assoc_opt q st.inflight else None) with
           | Some o when o <> i && (if is "any_owner" then (tk st o).status <> Dead && (tk st o).status <> Done else stepping st o) ->
               met "wait on another task's run";
               Step (set_task st i { t with status = RunWait (q, o) }, [ Release i; Idle ])
           | _ ->
               let inflight = if memo && not (List.mem_assoc q st.inflight) then List.sort compare ((q, i) :: st.inflight) else st.inflight in
               let t = note_ask t q in
               let t = { t with stack = { key = q; prog = pid !sys.rules.(q); pc = 0; recd = Some []; res = [] } :: t.stack } in
               Step ({ (set_task st i t) with inflight }, []))
  | Asks qs ->
      let st, ms = List.fold_left (fun (st, ms) (k, q) ->
          let st, _, cs = start_task st (task_of t.space (pid [ Ask q ]) (Question (i, k)) (300 + k) (-1) (keys_of t)) in (st, ms @ cs))
          (st, []) (List.mapi (fun k q -> (k, q)) qs) in
      let st = set_task st i { (tk st i) with join = List.map (fun _ -> None) qs } in
      let st, own = parks st Parked in
      Step (st, ms @ own)
  | Spawn b ->
      let st = set_task st i (spoil (advance t ROk)) in
      let st, _, cs = start_task st (task_of t.space (pid b) Check (1000 + fr.prog * 16 + fr.pc) (-1) (keys_of t)) in
      Step (st, cs)
  | Attempt (l, b) ->
      if List.exists (fun h -> match (sp st h).kind with Trial_ -> true | _ -> false) (chain st t.space) then met "open an attempt inside a trial";
      let st, n = new_space st (fresh_space l Frame t.space i) in
      let st, _, cs = start_task st (task_of n (pid b) (Body n) (100 + l) (-1) (keys_of t)) in
      let st, cs = publish st n cs in
      let st, own = parks st (Waiter n) in
      Step (st, cs @ own)
  | Trial _ -> let st, own = parks st Opener in Step (st, own)
  | Round (l, q) ->
      if List.mem q (keys_of t) then Step (set_task st i (advance (note_ask t q) RItself), []) else
      let st, n = new_space st (fresh_space l (Round_ (q, 0)) t.space i) in
      let st, _, cs = start_task st (task_of n (pid !sys.rules.(q)) RoundRule (200 + l) q (keys_of t)) in
      let st, cs = publish st n cs in
      let st, own = parks st (Waiter n) in
      Step (st, cs @ own)

(* ------------------------------------------------------------ micro steps *)

let apply_micro st m =
  match m with
  | Inc s -> bump st s 1
  | Dec s -> bump st s (-1)
  | Push i -> let t = tk st i in if t.status = Woken then set_task st i { t with status = Ready } else st
  | Unlock f -> { st with locks = set st.locks f (-1) }
  | Release o -> { st with tasks = Array.map (fun t -> match t.status with RunWait (_, o') when o' = o -> { t with status = Ready } | _ -> t) st.tasks }
  | ReleaseRun (q, o) ->
      { st with tasks = Array.map (fun t -> match t.status with RunWait (q', o') when o' = o && q' = q -> { t with status = Ready } | _ -> t) st.tasks }
  | Idle -> st
  | DropBlocked j ->
      let t = tk st j in
      if t.status = Dead then st
      else List.fold_left (fun st s -> bump st s (-1)) (set_task st j { t with status = Dead; counted = [] }) t.counted

(* What a step wrote, locked by its taker [who] where no one else holds
   it: its micro steps then let the locks go before the thread lets go
   of the task. None where another holds one. *)
let take_locks st who ms =
  let fs = List.sort_uniq compare !written in
  if List.exists (fun f -> st.locks.(f) <> -1 && st.locks.(f) <> who) fs then None else
  let fs = List.filter (fun f -> st.locks.(f) <> who) fs in
  let st = { st with locks = Array.mapi (fun f h -> if List.mem f fs then who else h) st.locks } in
  let unlocks = List.map (fun f -> Unlock f) fs in
  let rec put = function [] -> unlocks | Idle :: rest -> unlocks @ (Idle :: rest) | m :: rest -> m :: put rest in
  Some (st, put ms)

(* ------------------------------------------------------------ the reference *)

(* [order]: every step ([`Any]), or a conflict only where nothing else
   can step ([`Conflicts_last]), or a conflict before anything else
   ([`Conflicts_first]). *)
let is_conflict st i = let t = tk st i in match t.stack with fr :: _ -> fr.pc < Array.length (code fr.prog) && current_op t = Fail | [] -> false
let ref_steps ?(order = `Any) st =
  if st.ended <> None then [] else
  let ready = List.filter (fun i -> match (tk st i).status with Ready | Woken -> true | _ -> false) (all_tasks st) in
  let conflicts = List.filter (is_conflict st) ready in
  let ready = match order with
    | `Conflicts_first when conflicts <> [] -> conflicts
    | `Conflicts_last when List.exists (fun i -> not (is_conflict st i)) ready || List.exists (settled st) (live_spaces st) ->
        List.filter (fun i -> not (is_conflict st i)) ready
    | _ -> ready in
  let groups_too = not (order = `Conflicts_first && conflicts <> []) in
  let tasks = List.filter_map (fun i ->
      match (tk st i).status with
      | Ready | Woken when List.mem i ready ->
          (match task_step ~memo:false ~threads:false st i with
           | Step (st', ms) ->
               let st' = List.fold_left apply_micro st' ms in
               Some st'
           | _ -> None)
      | _ -> None) (all_tasks st) in
  let groups = if not groups_too then [] else List.filter_map (fun g ->
      if settled st g then match space_step st g with Some (st', ms) -> Some (List.fold_left apply_micro st' ms) | None -> None
      else None) (live_spaces st) in
  tasks @ groups

(* ------------------------------------------------------------ the protocol *)

let show_status = function
  | Ready -> "ready" | Woken -> "woken" | Running -> "running" | Blocked (f, v) -> Printf.sprintf "blocked f%d>=%d" f v
  | BlockedWhole f -> Printf.sprintf "whole f%d" f | Opener -> "opener" | Waiter s -> Printf.sprintf "waiter %d" s
  | RunWait (q, o) -> Printf.sprintf "runwait q%d on %d" q o | Parked -> "parked" | Answering -> "answering" | Done -> "done" | Dead -> "dead"
let show_state st =
  if Sys.getenv_opt "DEBUG" = None then "" else
  "\n" ^ String.concat "\n" (Array.to_list (Array.mapi (fun i t -> Printf.sprintf "    task %d in %d: %s, counted [%s], pc %d of %s%s" i t.space (show_status t.status)
      (String.concat " " (List.map string_of_int t.counted)) (List.hd t.stack).pc (show_prog (Array.to_list (code (List.hd t.stack).prog)))
      (if held_by_thread st i then " (held)" else "")) st.tasks))
  ^ "\n" ^ String.concat "\n" (Array.to_list (Array.mapi (fun i s -> Printf.sprintf "    space %d label %d up %d count %d%s%s main %b layer %s" i s.label s.up s.count
      (if s.dead then " dead" else "") (if s.failed then " failed" else "") s.main
      (String.concat "," (List.map (fun (f, v) -> Printf.sprintf "f%d=%d" f v) s.layer))) st.spaces))
  ^ "\n    threads: " ^ String.concat "; " (Array.to_list (Array.map (function Free -> "free" | Busy (i, _, ms) -> Printf.sprintf "task %d, %d micro left" i (List.length ms)) st.threads))

let thread_steps st =
  if st.ended <> None then [] else
  let out = ref [] in
  let add x = out := x :: !out in
  let with_thread st k w = { st with threads = set st.threads k w } in
  let taken = ref false in
  if Array.for_all (function Busy _ -> true | Free -> false) st.threads && Array.length st.threads >= 3 then met "three threads busy at once";
  Array.iteri (fun k w ->
      match w with
      | Free ->
          (* threads are interchangeable: only the first free one takes *)
          if not !taken then begin
            taken := true;
            Array.iteri (fun i t -> if t.status = Ready && not (held_by_thread st i) then
                            add (Ok (with_thread (set_task st i { t with status = Running }) k (Busy (i, Start, []))))) st.tasks
          end
      | Busy (i, ph, m :: rest) ->
          let st' = apply_micro st m in
          add (Ok (with_thread st' k (if m = Idle then Free else Busy (i, ph, rest))))
      | Busy (i, Start, []) ->
          written := [];
          (match task_step ~memo:true ~threads:true st i with
           | Step (st', ms) ->
               (match take_locks st' i ms with Some (st', ms) -> add (Ok (with_thread st' k (Busy (i, Start, ms)))) | None -> ())
           | Needs_lock f -> add (Ok (with_thread st k (Busy (i, Locking f, []))))
           | No_step -> ())
      | Busy (i, Locking f, []) ->
          let t = tk st i in
          (match current_op t with
           | (Read _ | Tell _) when is "unlocked_read" -> add (Ok (with_thread st k (Busy (i, Registering, []))))
           | op ->
               if st.locks.(f) = -1 then begin
                 let st = { st with locks = set st.locks f i } in
                 match op with
                 | Read (f, v) | Tell (f, v) when at_least st t.space f v ->
                     let ev, r = match op with Read _ -> (EAtLeast (f, v), RRead) | _ -> (ETell (f, v), ROk) in
                     add (Ok (with_thread (set_task st i (note_all (advance t r) ev)) k (Busy (i, Start, [ Unlock f ]))))
                 | Read (f, v) | Tell (f, v) ->
                     let st = set_task st i { t with status = Blocked (f, v) } in
                     let st, cs = recount st i in
                     add (Ok (with_thread st k (Busy (i, Start, cs @ [ Unlock f; Release i; Idle ]))))
                 | Whole f ->
                     let st = set_task st i (spoil { t with status = BlockedWhole f }) in
                     let st, cs = recount st i in
                     add (Ok (with_thread st k (Busy (i, Start, cs @ [ Unlock f; Release i; Idle ]))))
                 | _ -> assert false
               end)
      | Busy (i, Registering, []) ->
          (* the value read before, not read again under the lock *)
          let t = tk st i in
          (match current_op t with
           | Read (f, v) | Tell (f, v) ->
               let st = set_task st i { t with status = Blocked (f, v) } in
               let st, cs = recount st i in
               add (Ok (with_thread st k (Busy (i, Start, cs @ [ Release i; Idle ]))))
           | _ -> assert false)) st.threads;
  (match st.settler with
   | Some (m :: rest) -> add (Ok { (apply_micro st m) with settler = (if rest = [] then None else Some rest) })
   | Some [] -> add (Ok { st with settler = None })
   | None ->
       List.iter (fun g ->
           if (sp st g).count = 0 && List.for_all (fun h -> (sp st h).count <> 0 || deferring st h) (inner st g) then begin
             written := [];
             match space_step st g with
             | Some (st', ms) ->
                 if not (settled st g) then add (Error (Printf.sprintf "false settle of the space of label %d%s" (sp st g).label (show_state st)))
                 else (match take_locks st' (-2) ms with
                     | Some (st', ms) -> add (Ok { st' with settler = (if ms = [] then None else Some ms) })
                     | None -> ())
             | None -> ()
           end) (live_spaces st));
  !out

(* ------------------------------------------------------------ exploring *)

let initial () =
  let b = { (fresh_space 0 Frame (-1) (-1)) with waiter = -1 } in
  let st = { spaces = [| b |]; tasks = [||]; records = []; inflight = []; locks = Array.make (Array.length !sys.makers) (-1);
             threads = Array.make workers Free; settler = None; ended = None } in
  let st, i = new_task st (task_of 0 (pid !sys.main) (Body 0) 0 (-1) []) in
  let st, cs = recount st i in
  let st = List.fold_left apply_micro st (cs @ [ Push i ]) in
  st

(* A state's fingerprint: the digest of each space and each task as
   bytes, in order, and of the rest; threads are interchangeable, so they
   are sorted. Two states share it where those bytes are equal. A space
   or a task a step left alone is the same value at the same place in
   the next state, so its digest is taken from the state before. *)
type parts = { p_spaces : (space * Digest.t) array; p_tasks : (task * Digest.t) array }
let no_parts = { p_spaces = [||]; p_tasks = [||] }
let bytes x = Marshal.to_string x [ Marshal.No_sharing ]
let digests before a =
  Array.mapi (fun i x -> (x, if i < Array.length before && fst before.(i) == x then snd before.(i) else Digest.string (bytes x))) a
let fingerprint before st =
  let ts = Array.copy st.threads in
  Array.sort compare ts;
  let parts = { p_spaces = digests before.p_spaces st.spaces; p_tasks = digests before.p_tasks st.tasks } in
  (Digest.string (bytes (Array.map snd parts.p_spaces, Array.map snd parts.p_tasks,
                         { st with spaces = [||]; tasks = [||]; threads = ts })),
   parts)

let show_ending = function
  | Faulted -> "fault"
  | Refused -> "refused"
  | Answered (l, rs) ->
      let rec sr = function
        | RRead -> "r" | RWhole v -> Printf.sprintf "w%d" v | RItself -> "it" | ROk -> "ok" | RNo -> "no"
        | RAsk l -> "(" ^ String.concat " " (List.map sr l) ^ ")" | RAsks ls -> "[" ^ String.concat "|" (List.map (fun l -> String.concat " " (List.map sr l)) ls) ^ "]" in
      Printf.sprintf "answered {%s} %s" (String.concat "," (List.map (fun (f, v) -> Printf.sprintf "f%d=%d" f v) l))
        (String.concat " " (List.map (fun (o, r) -> Printf.sprintf "%d:%s" o (String.concat "," (List.map sr r))) rs))

exception Found of string

(* Every ending of the reference. *)
let reference ?(order = `Any) () =
  let seen = Hashtbl.create 1024 and ends = ref [] in
  let rec go before st =
    let k, parts = fingerprint before st in
    if not (Hashtbl.mem seen k) then begin
      Hashtbl.add seen k ();
      if Hashtbl.length seen > cap then raise (Found "reference too big");
      match ref_steps ~order st with
      | [] -> let e = match st.ended with Some e -> e | None -> raise (Found "reference: nothing can move and the block has no verdict") in
          if not (List.mem e !ends) then ends := e :: !ends
      | sts -> List.iter (go parts) sts
    end in
  go no_parts (initial ());
  (!ends, Hashtbl.length seen)

let scan_counts st =
  let c = Array.make (Array.length st.spaces) 0 in
  Array.iter (fun t -> if t.status <> Dead then List.iter (fun s -> c.(s) <- c.(s) + 1) t.counted) st.tasks; c

(* Every interleaving of the protocol: the endings, or the first problem.
   A state met again on the path to it is a cycle: a run that need not
   end. *)
let protocol () =
  let colour = Hashtbl.create 4096 and ends = ref [] in
  let stack = ref [ `Enter (no_parts, initial ()) ] in
  while !stack <> [] do
    let top = List.hd !stack in
    stack := List.tl !stack;
    match top with
    | `Exit k -> Hashtbl.replace colour k 2
    | `Enter (before, st) ->
    let k, parts = fingerprint before st in
    match Hashtbl.find_opt colour k with
    | Some 1 -> raise (Found "livelock: a cycle of steps")
    | Some _ -> ()
    | None ->
      Hashtbl.add colour k 1;
      if Hashtbl.length colour > cap then raise (Found "cut");
      stack := `Exit k :: !stack;
      match thread_steps st with
      | [] ->
          (match st.ended with
           | Some e -> if not (List.mem e !ends) then ends := e :: !ends
           | None ->
               Array.iteri (fun i t -> match t.status with
                   | RunWait _ -> raise (Found (Printf.sprintf "deadlock: task %d waits on a run for ever" i))
                   | Ready | Woken | Running -> raise (Found (Printf.sprintf "stuck: task %d can step" i))
                   | Blocked (f, v) when alive st t.space && at_least st t.space f v -> raise (Found (Printf.sprintf "lost wake: task %d on f%d" i f))
                   | _ -> ()) st.tasks;
               let c = scan_counts st in
               List.iter (fun s -> if c.(s) <> (sp st s).count then
                             raise (Found (Printf.sprintf "count of space %d: %d against %d by a scan" s (sp st s).count c.(s)))) (live_spaces st);
               raise (Found "nothing can move and the block has no verdict"))
      | sts -> List.iter (function Ok st' -> stack := `Enter (parts, st') :: !stack | Error e -> raise (Found e)) sts
  done;
  (!ends, Hashtbl.length colour)

(* One system: the reference, then the protocol against it. *)
let check s =
  sys := s;
  Hashtbl.reset prog_table; prog_arr := [||];
  match reference () with
  | exception Found e -> `Skip e
  | ref_ends, n ->
      let clean = List.filter (fun e -> e <> Faulted) ref_ends in
      if List.length clean > 1 then `Problem ("the reference ends in two ways: " ^ String.concat " / " (List.map show_ending ref_ends), n)
      else match protocol () with
        | exception Found "cut" -> `Cut n
        | exception Found e -> `Problem (e, n)
        | ends, m ->
            match List.find_opt (fun e -> not (List.mem e ref_ends)) ends with
            | Some e -> `Problem (Printf.sprintf "ending %s, which the reference does not reach (%s)" (show_ending e)
                                    (String.concat " / " (List.map show_ending ref_ends)), n + m)
            | None -> `Ok (n + m)

(* ------------------------------------------------------------ systems *)

(* Facts: f0 and f1 made in B, f1 read whole; f2 made in the attempt of
   label 1; f3 made in the attempt of label 3, read whole. Labels: 1 and
   3 attempts, 2 a trial, 4 a round. Questions q0 and q1 propagate; q2
   assumes itself (a round). *)
let makers = [| 0; 0; 1; 3 |] and wholes = [| false; true; false; true |]

(* A program names only facts made around it: f0 and f1 anywhere, f2
   inside the attempt of label 1, f3 inside that of label 3. A rule may
   be asked anywhere, so it names f0 and f1 only. *)
let draw ?(nested = false) st =
  let r n = Random.State.int st n in
  let used = ref [] in
  let label l = if List.mem l !used then None else (used := l :: !used; Some l) in
  let pick l = List.nth l (r (List.length l)) in
  let rec prog depth ~rule facts len = List.concat (List.init len (fun _ -> op depth ~rule facts))
  and op depth ~rule facts =
    match r 14 with
    | 0 | 1 | 13 -> [ Tell (pick facts, 1 + r 2) ]
    | 2 | 3 -> [ Read (pick facts, 1 + r 2) ]
    | 4 -> [ Whole (pick (List.filter (fun f -> wholes.(f)) facts)) ]
    | 5 when depth > 0 -> [ Fail ]
    | 6 | 7 -> [ Ask (r 2) ]
    | 8 -> [ Asks [ r 2; r 2 ] ]
    | 9 when depth < 2 && not rule -> [ Spawn (prog (depth + 1) ~rule facts (1 + r 2)) ]
    | 10 when depth < 2 && not rule ->
        let l = if depth = 0 then 1 else 3 in
        (match label l with Some l -> [ Attempt (l, prog (depth + 1) ~rule (facts @ (if l = 1 then [ 2 ] else [ 3 ])) (1 + r 3)) ] | None -> [])
    | 11 when depth < 2 -> (match label 2 with Some l -> [ Trial (l, prog (depth + 1) ~rule facts (1 + r 2)) ] | None -> [])
    | 12 -> (match label 4 with Some l -> [ Round (l, 2) ] | None -> [])
    | _ -> [ Read (pick facts, 1 + r 2) ] in
  let main = if nested then begin
      (* an attempt inside a trial inside the block, always *)
      used := [ 1; 2; 3 ];
      let around = prog 1 ~rule:false [ 0; 1 ] (r 2) and before = prog 2 ~rule:false [ 0; 1 ] (r 2) in
      let body = prog 2 ~rule:false [ 0; 1; 3 ] (1 + r 3) and after = prog 2 ~rule:false [ 0; 1 ] (r 2) in
      around @ [ Trial (2, before @ [ Attempt (3, body) ] @ after) ] @ prog 1 ~rule:false [ 0; 1 ] (1 + r 2)
    end else prog 0 ~rule:false [ 0; 1 ] (2 + r 3) in
  let rules = Array.init 3 (fun _ -> prog 1 ~rule:true [ 0; 1 ] (r 3)) in
  { main; rules; makers; wholes }

(* Written by hand: each space step, and each variant's failure. *)
let named = [
  "a check reads what the block tells, beside a trial and an attempt inside it",
  { main = [ Spawn [ Read (0, 1); Tell (0, 2) ]; Trial (2, [ Attempt (1, [ Tell (2, 1); Read (0, 2) ]) ]); Tell (0, 1) ];
    rules = [| []; []; [] |]; makers; wholes };
  "three checks tell and read one fact",
  { main = [ Spawn [ Read (0, 1); Tell (0, 2) ]; Spawn [ Read (0, 2) ]; Spawn [ Tell (0, 1) ] ];
    rules = [| []; []; [] |]; makers; wholes };
  "a fact read whole, written by three checks",
  { main = [ Spawn [ Tell (1, 1) ]; Spawn [ Tell (1, 2) ]; Whole 1; Tell (0, 1) ];
    rules = [| []; []; [] |]; makers; wholes };
  "a conflict in an attempt inside an attempt, a check of it blocked",
  { main = [ Attempt (1, [ Attempt (3, [ Spawn [ Read (0, 1) ]; Fail ]); Read (0, 1) ]); Tell (0, 1) ];
    rules = [| []; []; [] |]; makers; wholes };
  "a round run again, its frame's check waiting on what it tells",
  { main = [ Spawn [ Read (0, 1) ]; Round (4, 2) ];
    rules = [| []; []; [ Tell (0, 1); Ask 2 ] |]; makers; wholes };
  "one question asked by three tasks while its run waits on a fact",
  { main = [ Spawn [ Ask 0 ]; Spawn [ Ask 0 ]; Ask 0; Tell (0, 1) ];
    rules = [| [ Read (0, 1); Tell (0, 2) ]; []; [] |]; makers; wholes };
  "a question whose run opens a trial, asked by two",
  { main = [ Spawn [ Ask 0 ]; Ask 0 ];
    rules = [| [ Trial (2, [ Tell (0, 1) ]) ]; []; [] |]; makers; wholes };
  "a question whose run reads a fact whole, asked by two",
  { main = [ Spawn [ Ask 0 ]; Spawn [ Tell (1, 1) ]; Ask 0 ];
    rules = [| [ Whole 1 ]; []; [] |]; makers; wholes };
  "a record taken where what it read does not hold",
  { main = [ Attempt (1, [ Tell (2, 1); Ask 0 ]); Spawn [ Ask 1 ]; Ask 1 ];
    rules = [| [ Read (2, 1) ]; [ Ask 0 ]; [] |]; makers; wholes };
  "asks of two questions, the first reads what the second tells",
  { main = [ Asks [ 0; 1 ]; Tell (0, 1) ];
    rules = [| [ Read (0, 2) ]; [ Tell (0, 2) ]; [] |]; makers; wholes };
  "a record made in a trial that fails, asked again outside it",
  { main = [ Trial (2, [ Tell (0, 1); Ask 0; Fail ]); Ask 0 ];
    rules = [| [ Read (0, 1) ]; []; [] |]; makers; wholes };
  "an attempt that has answered, beside the blocked check of a failed attempt inside it",
  { main = [ Attempt (1, [ Attempt (3, [ Spawn [ Read (0, 1) ]; Fail ]) ]); Tell (0, 1) ];
    rules = [| []; []; [] |]; makers; wholes };
  "a stuck attempt refused inside a trial",
  { main = [ Trial (2, [ Attempt (1, [ Read (2, 1) ]) ]); Tell (0, 1) ];
    rules = [| []; []; [] |]; makers; wholes };
]

(* Systems aimed at a fault: tasks of an attempt that read a fact whole,
   write it and fail, beside each other, the attempt alone, inside
   another or inside a trial. *)
let draw_faulty st =
  let r n = Random.State.int st n in
  let rec op depth = match r 9 with
    | 0 | 1 -> Tell ((if r 3 = 0 then 1 else 3), 1 + r 3)
    | 2 | 3 -> Whole (if r 3 = 0 then 1 else 3)
    | 4 -> Fail
    | 5 -> Read ((if r 2 = 0 then 0 else 3), 1)
    | 6 -> Tell (0, 1)
    | _ -> if depth = 0 then Spawn (List.init (1 + r 3) (fun _ -> op 1)) else Tell (3, 1 + r 3) in
  let body = List.init (2 + r 4) (fun _ -> op 0) in
  let main = match r 3 with
    | 0 -> [ Attempt (3, body) ]
    | 1 -> [ Attempt (1, [ Spawn [ op 1 ]; Attempt (3, body); op 1 ]) ]
    | _ -> [ Spawn [ op 1 ]; Trial (2, [ Attempt (3, body); op 1 ]) ] in
  { main = main @ [ Tell (0, 2) ]; rules = [| []; []; [] |]; makers; wholes }

(* Where some order faults: whether every order with conflicts last
   faults, and whether one with conflicts first does. *)
let faults seed count =
  let rs = Random.State.make [| seed |] in
  let some = ref 0 and quasi = ref 0 and last_all = ref 0 and last_some = ref 0 and first_none = ref 0 and first = ref None in
  for _ = 1 to count do
    let s = draw_faulty rs in
    sys := s; Hashtbl.reset prog_table; prog_arr := [||];
    match reference () with
    | exception Found _ -> ()
    | ends, _ ->
        if List.mem Faulted ends then begin
          incr some;
          if List.exists (fun e -> e <> Faulted) ends then incr quasi;
          (match reference ~order:`Conflicts_last () with
           | exception Found _ -> ()
           | last, _ ->
               if List.for_all (fun e -> e = Faulted) last then incr last_all
               else if List.mem Faulted last then incr last_some
               else if !first = None then first := Some s);
          (match reference ~order:`Conflicts_first () with
           | exception Found _ -> ()
           | f, _ -> if not (List.mem Faulted f) then incr first_none)
        end
  done;
  Printf.printf "%d systems drawn from seed %d: %d fault in some order, %d of them only in some orders\n" count seed !some !quasi;
  Printf.printf "  conflicts last: %d fault in every such order, %d in some, %d in none\n" !last_all !last_some (!some - !last_all - !last_some);
  Printf.printf "  conflicts first: %d fault in no such order\n" !first_none;
  match !first with Some s -> Printf.printf "  first that conflicts last misses: %s\n" (show_system s) | None -> ()

let report name = function
  | `Ok n -> Printf.printf "  ok      %-70s %d states\n%!" name n; true
  | `Cut n -> Printf.printf "  cut     %-70s %d states\n%!" name n; true
  | `Skip e -> Printf.printf "  skipped %-70s %s\n%!" name e; true
  | `Problem (e, _) -> Printf.printf "  FAILED  %-70s %s\n%!" name e; false

let () =
  if Array.length Sys.argv > 3 && Sys.argv.(1) = "faults" then faults (int_of_string Sys.argv.(2)) (int_of_string Sys.argv.(3))
  else if Array.length Sys.argv > 1 && Sys.argv.(1) = "named" then begin
    Printf.printf "variant %S, %d workers\n" variant workers;
    let fails = List.filter (fun (name, s) -> not (report name (check s))) named in
    Printf.printf "%d of %d failed\n" (List.length fails) (List.length named)
  end else begin
    let nested = Array.length Sys.argv > 3 && Sys.argv.(3) = "nested" in
    let seed = try int_of_string Sys.argv.(1) with _ -> 1 and count = try int_of_string Sys.argv.(2) with _ -> 100 in
    let rs = Random.State.make [| seed |] in
    let skips = Hashtbl.create 8 in
    let kinds = Hashtbl.create 16 in
    let ok = ref 0 and cut = ref 0 and skip = ref 0 and states = ref 0 and most = ref 0 and first = ref None in
    let t0 = Unix.gettimeofday () in
    (try for k = 1 to count do
         let s = draw ~nested rs in
         Hashtbl.reset reached;
         let c = check s in
         Hashtbl.iter (fun kind () -> Hashtbl.replace kinds kind (1 + Option.value ~default:0 (Hashtbl.find_opt kinds kind))) reached;
         match c with
         | `Ok n -> incr ok; states := !states + n; most := max !most n
         | `Cut _ -> incr cut
         | `Skip e -> incr skip; Hashtbl.replace skips e (1 + Option.value ~default:0 (Hashtbl.find_opt skips e))
         | `Problem (e, _) -> first := Some (k, e, s); raise Exit
       done with Exit -> ());
    Printf.printf "variant %S, %d workers, seed %d: %d systems in every interleaving, %d states (%d at most), %d cut at %d, %d skipped, %.0f s\n"
      variant workers seed !ok !states !most !cut cap !skip (Unix.gettimeofday () -. t0);
    Hashtbl.iter (fun e n -> Printf.printf "  skipped %d: %s\n" n e) skips;
    List.iter (fun (kind, n) -> Printf.printf "  %6d systems %s\n" n kind)
      (List.sort compare (Hashtbl.fold (fun k n acc -> (k, n) :: acc) kinds []));
    match !first with
    | Some (k, e, s) -> Printf.printf "FAILED at system %d: %s\n  %s\n" k e (show_system s); exit 1
    | None -> ()
  end
