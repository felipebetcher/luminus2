import subprocess, sys
base = "scratchpad/foundation/audit/decisions/changes"
for f in sys.argv[1:]:
    print("--", f)
    try:
        r = subprocess.run(["compiler/target/debug/luminus", "check", "--root", "std=tests/std", base + "/syntax2/" + f],
                           capture_output=True, text=True, timeout=50)
        out = (r.stdout + r.stderr).splitlines()
        print("\n".join(out[:14]))
        print("rc=%d" % r.returncode)
    except subprocess.TimeoutExpired:
        print("TIMEOUT")
