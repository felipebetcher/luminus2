(* Three designs of how work that cannot go on is kept and taken up, over
   the same programs, facts and verbs, so that one harness compares them.

   - A: the design (Design.v), its extracted evaluator. A rule that meets
     a fact not final stops; a check whose question stops is kept, and its
     question is asked again from the start when the fact is told; a block
     that stops is kept by the conductor and tried again whole.
   - B: nothing is run again. A read that cannot answer parks the rest of
     its program on the fact, and the tell of the fact takes it up there.
     A check is a task of its own beside the rule that made it. An attempt
     is a group of tasks, taken back as a group. A group decides only
     where it is stable: nothing in it waits on a fact made outside it
     (AKL's stability, Janson and Haridi), and only then it chooses, the
     least stage then the earliest place. A conflict fails the group and
     drops what is parked in it. A group that is stable and can neither
     move nor choose is refused: nothing can provide what it waits on. A
     block is a group with no parent; its facts leave when its try ends.
   - C: no check is ever kept. A read that cannot answer stops the block,
     taken back; the conductor runs the block again whole once another
     block's facts have come. A check is asked where it is made.

   Each counts its steps, one per verb run, and its waits. *)
open Engine
open Lang

type lang = {
  improve : int -> int -> int -> int option;
  final : int -> int -> bool;
  whole : int -> int option;        (* each fact read whole, with the value it starts from *)
  rule : int -> prog;
  declare : int -> declared;
}

(* What a conductor's run ends with. A verdict is the block's answer; a
   refusal is -1, a conflict -2 with its report. *)
type verdict = Decided of int | Undecided
type ended = {
  verdicts : (int * verdict) list;
  owned : (int * int) list;
  report : (int * (int * int) option) list;
  steps : int;
  waits : int;
}

let latest fs = List.fold_left (fun acc (f, v) -> if List.mem_assoc f acc then acc else (f, v) :: acc) [] fs |> List.sort compare
let owned_only fs = List.filter (fun (f, _) -> match fact_of_code f with Owned _ -> true | Made _ -> false) (latest fs)
let agrees l q a r = match r with Ok b -> (match (l.declare q).join_of b a with Some c -> c = b | None -> false) | Refused _ -> false
let reads l facts q =
  match q with
  | Final f -> (match List.assoc_opt (fact_code f) facts with Some w when l.final (fact_code f) w -> Some (Ok w) | _ -> None)
  | AtLeast (f, v) ->
      (match List.assoc_opt (fact_code f) facts with Some w when l.improve (fact_code f) v w = Some w -> Some (Ok 0) | _ -> None)
  | _ -> None
let read_fact = function Final f | AtLeast (f, _) -> fact_code f | _ -> 0
let owner f = match fact_of_code f with Owned (b, _) -> Some b | Made _ -> None
(* The blocks whose facts are given at the start, given as having
   answered: a block has left once it has a verdict. *)
let answered start =
  List.sort_uniq compare (List.filter_map (fun (f, _) -> match owner f with
      | Some k -> Option.map (fun b -> (block_kind b, Ok 1)) (List.find_opt (fun b -> block_key b = k) [0; 1; 2; 3])
      | None -> None) start)
let passed l q r = match r with Ok w when not ((l.declare q).passes w) -> Refused not_passed | r -> r
(* A block's fact holds no hole: a value that mentions one is refused. *)
let holds_hole f v = owner f <> None && v >= Codes.offset && fst (Codes.of_nat v) > 0

(* ------------------------------------------------------------ C *)

module C = struct
  exception Wait of int
  exception Clash of int * int
  type st = { l : lang; mutable facts : (int * int) list; mutable steps : int; mutable cells : int;
              left : (int, unit) Hashtbl.t }
  (* Where work runs: its block, the questions open, whether the innermost
     attempt is the block's try, the cells made inside it, how deep. *)
  type ctx = { block : int; opened : int list; in_try : bool; mine : int list ref; depth : int }

  let rec eval st ctx p : result =
    st.steps <- st.steps + 1;
    match p with
    | Ret r -> r
    | Ask ((Final f | AtLeast (f, _)) as q, k) ->
        let visible = match owner (fact_code f) with Some b -> b = ctx.block || Hashtbl.mem st.left b | None -> true in
        (match (if visible then reads st.l st.facts q else None) with Some r -> eval st ctx (k r) | None -> raise (Wait (read_fact q)))
    | Ask (NewCell _, k) ->
        st.cells <- st.cells + 1;
        let n = Codes.to_nat (1 + ctx.block, 1000 + st.cells) in
        ctx.mine := n :: !(ctx.mine); eval st ctx (k (Ok n))
    | Ask (Ruled (q, _), k) when (st.l.declare q).stage > 0 -> eval st ctx (k (Refused not_yet))
    | Ask (Ruled (q, _), k) ->
        let key = key_of q [] in
        if List.mem key ctx.opened then eval st ctx (k (Refused asks_itself))
        else
          let block = if ctx.opened = [] then key else ctx.block in
          let r = eval st { ctx with block; opened = key :: ctx.opened; depth = ctx.depth + 1 } (st.l.rule q) in
          eval st ctx (k (passed st.l q r))
    | Ask (_, k) -> eval st ctx (k (Refused no_entry))
    | Tell (f, v, rest) ->
        let code = fact_code f in
        let inside = match f with Owned (b, _) -> ctx.in_try && b = ctx.block | Made n -> List.mem n !(ctx.mine) in
        if not inside || holds_hole code v then raise (Clash (code, v));
        (match List.assoc_opt code st.facts with
         | None -> st.facts <- (code, v) :: st.facts
         | Some w -> (match st.l.improve code w v with
                      | None -> raise (Clash (code, v))
                      | Some u -> if u <> w then st.facts <- (code, u) :: st.facts));
        eval st ctx rest
    | Check (q, _, a, rest) ->
        let key = key_of q [] in
        let r = if List.mem key ctx.opened then Refused asks_itself
          else passed st.l q (eval st { ctx with opened = key :: ctx.opened; depth = ctx.depth + 1 } (st.l.rule q)) in
        if agrees st.l q a r then eval st ctx rest else raise (Clash (q, a))
    | Put (_, _, k) -> eval st ctx (k (Refused put_refused))
    | Attempt (body, k) ->
        let before = st.facts in
        (* the block's try: the attempt that opens its question's rule *)
        let first = ctx.depth = 1 && not ctx.in_try && List.length ctx.opened = 1 in
        let inner = { ctx with in_try = first; mine = ref !(ctx.mine) } in
        (match eval st inner body with
         | Ok v -> ctx.mine := !(inner.mine); eval st ctx (k (Ok v))
         | Refused d -> st.facts <- before; eval st ctx (k (Refused d))
         | exception Clash (f, v) -> st.facts <- before; if first then raise (Clash (f, v)) else eval st ctx (k (Refused conflicted))
         | exception (Wait _ as w) -> st.facts <- before; raise w)

  let conduct l blocks order start : ended =
    let st = { l; facts = start; steps = 0; cells = 0; left = Hashtbl.create 4 } in
    (* facts there at the start are other blocks' facts, left *)
    List.iter (fun (f, _) -> match owner f with Some b -> Hashtbl.replace st.left b () | None -> ()) start;
    let verdicts = Hashtbl.create 4 and report = Hashtbl.create 4 and waits = ref 0 in
    let changed = ref true in
    while !changed do
      changed := false;
      List.iter (fun b ->
          if not (Hashtbl.mem verdicts b) then begin
            let ctx = { block = 0; opened = []; in_try = false; mine = ref []; depth = 0 } in
            let decide v = Hashtbl.replace verdicts b v; Hashtbl.replace st.left (block_key b) (); changed := true in
            match eval st ctx (Ask (Ruled (block_kind b, []), fun r -> Ret r)) with
            | Ok v -> decide v
            | Refused _ -> decide (-1)
            | exception Wait _ -> incr waits
            | exception Clash (f, v) -> Hashtbl.replace report b (f, v); decide (-2)
          end) order
    done;
    { verdicts = List.map (fun b -> (b, match Hashtbl.find_opt verdicts b with Some v -> Decided v | None -> Undecided)) blocks;
      owned = owned_only st.facts; report = List.map (fun b -> (b, Hashtbl.find_opt report b)) blocks;
      steps = st.steps; waits = !waits }
end

(* ------------------------------------------------------------ B *)

module B = struct
  (* Variants (execution-rules.md):
     - [b1]: a body that refuses or conflicts gives its continuation one
       fixed refusal, at once, with no settling;
     - [b2]: inside an attempt, a tell of a fact made outside it (a cell,
       or the block's own fact, made in the block) is an ask: it stands
       where the fact holds the value already, conflicts where the join
       refuses, and waits for the outside otherwise. Another block's fact
       has one teller, and a tell of it stays a conflict;
     - [b3]: what is chosen first is what was kept first, not the
       earliest place in the text. *)
  type variant = { b1 : bool; b2 : bool; b3 : bool }
  let plain = { b1 = false; b2 = false; b3 = false }
  let kept = ref 0
  type group = {
    parent : group option;
    depth : int;
    block : int;                                    (* the key of the block *)
    is_try : bool;                                  (* the block's try: the block's facts are told in it *)
    mutable log : (int * int option) list;          (* what it told, and what each fact held before *)
    mutable mine : int list;                        (* cells made in it *)
    mutable live : int;                             (* its tasks ready or running *)
    mutable parked : (int * (unit -> unit)) list;   (* fact, the rest of a task *)
    mutable later : (int * int list * (unit -> unit)) list; (* stage, place, an item to choose *)
    mutable main : result option;                   (* what its own task answered *)
    mutable clash : (int * int) option;
    mutable ended : bool;
    mutable on_end : outcome -> unit;
  }
  type st = {
    l : lang;
    v : variant;
    mutable facts : (int * int) list;
    mutable steps : int;
    mutable waits : int;
    mutable cells : int;
    mutable ready : (group * (unit -> unit)) list;
    pick : int -> int;                              (* which of n ready tasks runs next *)
    left : (int, unit) Hashtbl.t;                   (* blocks whose facts have left *)
    finished : (int, unit) Hashtbl.t;               (* blocks ended, kept or refused: their facts come no more *)
    mutable groups : group list;                    (* every group not ended *)
    clashes : (int, int * int) Hashtbl.t;           (* a block's try that met a conflict: what *)
  }

  let rec dead g = g.ended || g.clash <> None || (match g.parent with Some p -> dead p | None -> false)
  let rec within g a = g == a || (match g.parent with Some p -> within p a | None -> false)
  let made_in st g f = match fact_of_code f with
    | Owned (b, _) -> b = g.block && (g.is_try || List.exists (fun h -> h.is_try && within h g && h.block = b) st.groups)
    | Made n -> List.exists (fun h -> within h g && List.mem n h.mine) (g :: st.groups)
  let told_here g f = match fact_of_code f with
    | Owned (b, _) -> g.is_try && b = g.block
    | Made n -> List.mem n g.mine
  let visible st g f = match owner f with Some b -> b = g.block || Hashtbl.mem st.left b | None -> true
  let enqueue st g t = g.live <- g.live + 1; st.ready <- st.ready @ [ (g, t) ]

  let finish_hook : (st -> group -> outcome -> unit) ref = ref (fun _ _ _ -> ())

  (* Run a task's program until it ends or parks. [k] gets its answer. *)
  let rec run st g (p : prog) (place : int list) (k : result -> unit) : unit =
    if dead g then () else begin
      st.steps <- st.steps + 1;
      let next = match place with h :: t -> (h + 1) :: t | [] -> [1] in
      match p with
      | Ret r -> k r
      | Ask ((Final _ | AtLeast _) as q, kq) ->
          let f = read_fact q in
          (match (if visible st g f then reads st.l st.facts q else None) with
           | Some r -> run st g (kq r) next k
           | None ->
               st.waits <- st.waits + 1; g.live <- g.live - 1;
               g.parked <- (f, fun () -> run st g p place k) :: g.parked)
      | Ask (NewCell _, kq) ->
          st.cells <- st.cells + 1;
          let n = Codes.to_nat (1 + g.block, 2000 + st.cells) in
          g.mine <- n :: g.mine; run st g (kq (Ok n)) next k
      | Ask (Ruled (q, _), kq) when (st.l.declare q).stage > 0 -> run st g (kq (Refused not_yet)) next k
      | Ask (Ruled (q, _), kq) -> run st g (st.l.rule q) (0 :: place) (fun r -> run st g (kq (passed st.l q r)) next k)
      | Ask (_, kq) -> run st g (kq (Refused no_entry)) next k
      | Tell (f, v, rest) ->
          let code = fact_code f in
          if holds_hole code v then clash st g code v
          else if not (told_here g code) && st.v.b2 && not g.is_try && g.parent <> None
                  && (match owner code with Some b -> b = g.block | None -> true) then
            (match List.assoc_opt code st.facts with
             | Some w when st.l.improve code w v = Some w -> run st g rest next k
             | Some w when st.l.improve code w v = None -> clash st g code v
             | _ -> st.waits <- st.waits + 1; g.live <- g.live - 1;
                    g.parked <- (code, fun () -> run st g p place k) :: g.parked)
          else if not (told_here g code) then clash st g code v
          else (match List.assoc_opt code st.facts with
                | None -> write st g code None v; run st g rest next k
                | Some w -> (match st.l.improve code w v with
                             | None -> clash st g code v
                             | Some u -> if u <> w then write st g code (Some w) u; run st g rest next k))
      | Check (q, us, a, rest) ->
          ignore us;
          let item () = run st g (st.l.rule q) (0 :: place) (fun r ->
              if agrees st.l q a (passed st.l q r) then g.live <- g.live - 1 else clash st g q a) in
          if (st.l.declare q).stage = 0 then (g.live <- g.live + 1; item ())
          else begin
            incr kept;
            let order = if st.v.b3 then [ !kept ] else place in
            g.later <- ((st.l.declare q).stage, order, item) :: g.later
          end;
          run st g rest next k
      | Put (_, _, kp) -> run st g (kp (Refused put_refused)) next k
      | Attempt (body, ka) ->
          let c = { parent = Some g; depth = g.depth + 1; block = g.block; is_try = g.parent = None && place = [0];
                    log = []; mine = []; live = 1; parked = []; later = []; main = None; clash = None; ended = false;
                    on_end = (fun _ -> ()) } in
          st.groups <- c :: st.groups;
          c.on_end <- (fun o -> enqueue st g (fun () ->
              run st g (ka (match o with Gives r -> r | Stops _ -> Refused conflicted)) next k));
          (* the task that opened the attempt waits for it, in it *)
          g.live <- g.live - 1;
          run st c body [0] (fun r -> c.main <- Some r; c.live <- c.live - 1;
            match r with Refused _ when st.v.b1 && not c.ended -> finish_now st c (Gives (Refused conflicted)) | _ -> ())
    end

  and write st g code old v =
    g.log <- (code, old) :: g.log;
    st.facts <- (code, v) :: List.remove_assoc code st.facts;
    List.iter (fun h ->
        if within h g then begin
          let woken, kept = List.partition (fun (f, _) -> f = code) h.parked in
          h.parked <- kept;
          List.iter (fun (_, t) -> enqueue st h t) woken
        end) (g :: st.groups)

  and clash st g code v =
    if g.clash = None then g.clash <- Some (code, v);
    if st.v.b1 && g.parent <> None && not g.ended then finish_now st g (Stops (Conflict (code, v, [])))

  (* For [b1]: the group ends at once, taken back. *)
  and finish_now st g o = !finish_hook st g o


  (* A group ends: kept, or taken back. A block's try kept lets its facts
     leave, and wakes what other blocks parked on them. *)
  let finish st g o =
    g.ended <- true;
    st.groups <- List.filter (fun h -> h != g) st.groups;
    (match o with
     | Gives (Ok _) ->
         (match g.parent with Some p -> p.log <- g.log @ p.log; p.mine <- g.mine @ p.mine | None -> ());
         if g.is_try then begin
           Hashtbl.replace st.left g.block ();
           List.iter (fun h ->
               let woken, kept = List.partition (fun (f, _) -> owner f = Some g.block) h.parked in
               h.parked <- kept; List.iter (fun (_, t) -> enqueue st h t) woken) st.groups
         end
     | _ ->
         (match o with Stops (Conflict (f, v, _)) when g.is_try -> Hashtbl.replace st.clashes g.block (f, v) | _ -> ());
         List.iter (fun (code, old) ->
             st.facts <- List.remove_assoc code st.facts;
             match old with Some w -> st.facts <- (code, w) :: st.facts | None -> ()) g.log;
         List.iter (fun h -> if within h g && h != g then h.ended <- true) st.groups;
         st.groups <- List.filter (fun h -> not h.ended) st.groups);
    g.on_end o

  let () = finish_hook := finish
  let subtree st g = g :: List.filter (fun h -> h != g && within h g) st.groups

  (* With nothing ready: the deepest group that nothing outside it can
     move (stable) chooses, or ends. *)
  let step_stuck st =
    let quiet g = List.for_all (fun h -> h.live <= 0) (subtree st g) in
    let gone f = match owner f with Some b -> Hashtbl.mem st.finished b | None -> false in
    let stable g = List.for_all (fun h -> List.for_all (fun (f, _) -> made_in st g f || gone f) h.parked) (subtree st g) in
    let candidates = List.filter (fun g -> not (dead g) && quiet g && stable g) st.groups in
    let failed = List.filter (fun g -> g.clash <> None && not g.ended) st.groups in
    match failed with
    | g :: _ -> let (f, v) = Option.get g.clash in finish st g (Stops (Conflict (f, v, []))); true
    | [] ->
    match List.sort (fun a b -> compare b.depth a.depth) candidates with
    | [] -> false
    | g :: _ ->
        let items = List.concat_map (fun h -> List.map (fun (s, p, t) -> (s, (if st.v.b3 then p else List.rev p), h, t)) h.later) (subtree st g) in
        (match List.sort (fun (s, p, _, _) (s', p', _, _) -> compare (s, p) (s', p')) items with
         | (_, _, h, t) :: _ ->
             h.later <- List.filter (fun (_, _, t') -> t' != t) h.later;
             h.live <- h.live + 1; t ()
         | [] ->
             let open_children = List.filter (fun h -> h != g) (subtree st g) in
             (match List.sort (fun a b -> compare b.depth a.depth) open_children with
              | h :: _ -> finish st h (Gives (Refused 7))
              | [] ->
                  (match g.main with
                   | Some (Ok v) when g.parked = [] -> finish st g (Gives (Ok v))
                   | Some (Refused d) -> finish st g (Gives (Refused d))
                   | _ -> finish st g (Gives (Refused 7)))));
        true

  let drain st =
    let rec loop () =
      match st.ready with
      | _ :: _ ->
          let i = st.pick (List.length st.ready) in
          let (g, t) = List.nth st.ready i in
          st.ready <- List.filteri (fun j _ -> j <> i) st.ready;
          if dead g then g.live <- g.live - 1 else t ();
          loop ()
      | [] -> if step_stuck st then loop () in
    loop ()

  let conduct ?(pick = fun _ -> 0) ?(v = plain) l blocks order start : ended =
    let st = { l; v; facts = start; steps = 0; waits = 0; cells = 0; ready = []; pick; left = Hashtbl.create 4;
               finished = Hashtbl.create 4; groups = [];
               clashes = Hashtbl.create 4 } in
    List.iter (fun (f, _) -> match owner f with Some b -> Hashtbl.replace st.left b () | None -> ()) start;
    let verdicts = Hashtbl.create 4 and report = Hashtbl.create 4 in
    List.iter (fun b ->
        let g = { parent = None; depth = 0; block = block_key b; is_try = false; log = []; mine = []; live = 1; parked = [];
                  later = []; main = None; clash = None; ended = false; on_end = (fun _ -> ()) } in
        st.groups <- g :: st.groups;
        g.on_end <- (fun o ->
          Hashtbl.replace st.finished g.block ();
          (match o with
            | Gives (Ok v) -> Hashtbl.replace verdicts b v
            | Gives (Refused _) -> Hashtbl.replace verdicts b (-1)
            | Stops (Conflict (f, v, _)) -> Hashtbl.replace report b (f, v); Hashtbl.replace verdicts b (-2)
            | Stops _ -> ()));
        run st g (l.rule (block_kind b)) [0] (fun r -> g.main <- Some (passed l (block_kind b) r); g.live <- g.live - 1);
        drain st) order;
    drain st;
    { verdicts = List.map (fun b -> (b, match Hashtbl.find_opt verdicts b with Some v -> Decided v | None -> Undecided)) blocks;
      owned = owned_only st.facts;
      report = List.map (fun b -> (b, match Hashtbl.find_opt report b with Some r -> Some r | None -> Hashtbl.find_opt st.clashes (block_key b))) blocks;
      steps = st.steps; waits = st.waits }
end

(* ------------------------------------------------------------ M *)

(* The machine of ../Machine.v, extracted: B written in Rocq. *)
module M = struct
  let conduct ?(pick = fun _ -> 0) (l : lang) cells_of blocks order start : ended =
    let m0 = Engine.conductor (List.map block_kind order) start (answered start) in
    let m = Engine.run l.improve l.final l.whole cells_of shape_of rebuild l.rule l.declare equate role_of before run_at to_end decided 100000 pick m0 in
    { verdicts = List.map (fun b -> (b, match List.assoc_opt (block_kind b) m.verdicts with
                                       | Some (Ok v) -> Decided v | Some (Refused _) -> Decided (-1) | None -> Undecided)) blocks;
      owned = owned_only (match List.find_opt (fun g -> g.gid = []) m.groups with Some g -> g.layer | None -> []);
      report = List.map (fun b -> (b, List.find_map (fun (k, w) -> if k <> block_key b then None else match w with
                                                       | Clash (f, v) -> Some (f, v) | Unmet (q, a) -> Some (q, a) | Unequal (a, b) -> Some (a, b) | Cycle (x, v) -> Some (x, v) | Untaken (h, v) -> Some (h, v)
                                                       | Gave _ | Waited _ | FedBack _ | Twice _ -> None)
                                       (List.rev m.said))) blocks;
      steps = m.steps; waits = 0 }
end
