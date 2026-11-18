# Makes a variant of the design with one rule as it was before:
#   undone   an attempt is taken back where a check kept before it
#            refuses as it ends;
#   forever  a refused question, a refused frame and a round run again
#            wait on every check they kept, a check on a hole made inside
#            them included.
# Reads Design.v or DBounds.v from standard input, named by the second
# argument, and writes it with that rule replaced.
import sys

variant, which, text = sys.argv[1], sys.argv[2], sys.stdin.read()


def replace(old, new, n=1):
    """Replaces the n-th occurrence (from 1) of old."""
    global text
    at = -1
    for _ in range(n):
        at = text.find(old, at + 1)
        if at < 0:
            sys.exit("the rule to replace is not in " + which + ".v")
    text = text[:at] + new + text[at + len(old):]


if variant == 'undone' and which == 'Design':
    replace("""  | run_attempt_wake_stops s body k v s1 t s2 :
      tried s body (Gives (Ok v)) s1 -> wake s1 (committed s s1) (Stops t) s2 -> run s (Attempt body k) (Stops t) s2""",
            """  | run_attempt_wake_stops s body k v s1 t s2 :
      tried s body (Gives (Ok v)) s1 -> wake s1 (committed s s1) (Stops t) s2 -> (forall a b p, t <> Conflict a b p) ->
      run s (Attempt body k) (Stops t) s2
  | run_attempt_wake_undone s body k v s1 a b p s2 o s3 :
      tried s body (Gives (Ok v)) s1 -> wake s1 (committed s s1) (Stops (Conflict a b p)) s2 ->
      run (undo s s1) (k (Refused conflicted)) o s3 -> run s (Attempt body k) o s3""")
elif variant == 'undone':
    replace("""              | Some (Gives (Ok 0), s2) => go n (TRun (k (Ok v))) s2
              | Some (Gives _, _) => None
              | Some (Stops x, s2) => Some (Stops x, s2)""",
            """              | Some (Gives (Ok 0), s2) => go n (TRun (k (Ok v))) s2
              | Some (Gives _, _) => None
              | Some (Stops (Conflict _ _ _), _) => go n (TRun (k (Refused conflicted))) (undo s s1)
              | Some (Stops x, s2) => Some (Stops x, s2)""")
    replace("""           ++ inversion E; subst. eapply run_attempt_wake_stops; [apply (IH _ _ _ _ e2); discriminate | apply (IH _ _ _ _ e3); auto].""",
            """           ++ destruct x as [f| |a b p].
              ** inversion E; subst. eapply run_attempt_wake_stops; [apply (IH _ _ _ _ e2); discriminate | apply (IH _ _ _ _ e3); discriminate | intros a b p e; discriminate].
              ** inversion E; subst. contradiction.
              ** eapply run_attempt_wake_undone; [apply (IH _ _ _ _ e2); discriminate | apply (IH _ _ _ _ e3); discriminate | apply (IH _ _ _ _ E B)].""")
elif variant == 'forever' and which == 'Design':
    replace("Definition made_since (start : list nat) (f : nat) : bool :=",
            "Definition made_since (start : list nat) (f : nat) : bool := false.\n"
            "Definition made_since_now (start : list nat) (f : nat) : bool :=")
    frame = "staged s = false -> run (framed s) body (Gives (Refused d)) s1 -> "
    replace(frame + "waits_outside s1 (waiting s1)", frame + "first_wait (waiting s1)")
    replace(frame + "waits_outside s1 (waiting s1)", frame + "first_wait (waiting s1)")
elif variant == 'forever':
    replace("match waits_outside s1 (waiting s1) with", "match first_wait (waiting s1) with", 2)
    replace("destruct (waits_outside s2 (waiting s2)) as [f|] eqn:Wo; inversion E; subst.",
            "destruct (first_wait (waiting s2)) as [f|] eqn:Wo; inversion E; subst.", 2)
else:
    sys.exit("no variant " + variant)
sys.stdout.write(text)
