# Makes the variant of the design where an attempt is taken back when a
# check kept before it refuses as it ends: Design.v and DBounds.v, read
# from standard input by name, with that one rule replaced.
import sys
which, text = sys.argv[1], sys.stdin.read()
if which == 'Design':
    old = """  | run_attempt_wakes_conflict s body k v s1 d s2 :
      run (set_aside s) body (Gives (Ok v)) s1 -> waiting s1 = [] -> wake (rejoined s s1) (waiting s) (Gives (Refused d)) s2 ->
      run s (Attempt body k) (Stops (Conflict d)) s2"""
    new = """  | run_attempt_wakes_conflict s body k v s1 d s2 o s3 :
      run (set_aside s) body (Gives (Ok v)) s1 -> waiting s1 = [] -> wake (rejoined s s1) (waiting s) (Gives (Refused d)) s2 ->
      run (undo s (rejoined s s1)) (k (Refused d)) o s3 -> run s (Attempt body k) o s3"""
    pairs = [(old, new)]
else:
    pairs = [("""                  | Some (Gives (Ok _), _) => None
                  | Some (Gives (Refused d), s2) => Some (Stops (Conflict d), s2)""",
              """                  | Some (Gives (Ok _), _) => None
                  | Some (Gives (Refused d), s2) => go n (TRun (k (Refused d))) (undo s (rejoined s s1))"""),
             ("""--- inversion E; subst. eapply run_attempt_wakes_conflict; [apply (IH _ _ _ _ e2); discriminate | exact W2 | apply (IH _ _ _ _ e3); discriminate].""",
              """--- eapply run_attempt_wakes_conflict; [apply (IH _ _ _ _ e2); discriminate | exact W2 | apply (IH _ _ _ _ e3); discriminate | apply (IH _ _ _ _ E B)].""")]
for old, new in pairs:
    if old not in text:
        sys.exit("the rule to replace is not in " + which + ".v")
    text = text.replace(old, new)
sys.stdout.write(text)
