# Makes a variant of the design with one rule as it was before:
#   undone   an attempt is taken back where a check kept before it
#            refuses as it ends;
#   forever  a body taken back, a refused question and a round run
#            again wait on every check they kept, a check on a hole made
#            inside them included.
# Reads Design.v or DBounds.v from standard input, named by the second
# argument, and writes it with that rule replaced; the evaluator of
# DBounds.v reads the rule `forever` replaces, so it stays as it is.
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
    replace("| Gives (Refused _) | Stops (Conflict _ _ _) => waits_outside s1 (waiting s1)",
            "| Gives (Refused _) | Stops (Conflict _ _ _) => first_wait (waiting s1)")
elif variant == 'forever':
    pass
else:
    sys.exit("no variant " + variant)
sys.stdout.write(text)
