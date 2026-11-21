#!/bin/bash
# net.sh NAME PROFILE [VARIABLE=VALUE...]: builds the programs test in
# PROFILE (test or release) with the variables set at compile time, runs
# the programs net twice with the checker's measure, prints the totals,
# and compares what each block was said and the counts no change may move
# with the first run of the round (`/tmp/pm/reference.lines`).
set -e -o pipefail
name=$1; profile=$2; shift 2
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../../compiler"
flags=(); [ "$profile" = release ] && flags=(--release)
executable=$(env "$@" PATH="$HOME/.cargo/bin:$PATH" nice "$here/limit.py" 1200 14000 \
  cargo test -j 4 "${flags[@]}" -p luminus_cli --test programs --no-run 2>&1 \
  | tee /tmp/pm/build.log | sed -n 's/.*Executable tests\/programs.rs (\(.*\))/\1/p')
[ -n "$executable" ] || { grep -E '^error' -A12 /tmp/pm/build.log | head -40; exit 1; }
cp "$executable" "/tmp/pm/bin-$name-$profile"
lines() {
  awk -F'\t' '$1 != "measure" { print; next }
    { out = "measure"; for (i = 2; i <= NF; i++) { split($i, f, "=");
        if (f[1] ~ /^(rules_run|taken_from_memory|rounds|rounds_again|answered_at_once|steps|computations|stopped)$/) out = out "\t" $i }
      print out }' "$1" | sort
}
for run in a b; do
  file=/tmp/pm/$name-$profile-$run.measure; rm -f "$file"
  LUMINUS_THREADS=6 LUMINUS_MEASURE=$file "$here/limit.py" 300 12000 "/tmp/pm/bin-$name-$profile" net=programs 2>&1 | tail -2 | tr '\n' ' '
  echo
  printf '%s %s %s\t' "$name" "$profile" "$run"
  "$here/total.sh" "$file" | awk '$1 ~ /^(instructions|cycles|again_instructions|again_runs|taken_again|steps_again|stops_layout|stops_property|stops_read_again|stopped|waited_in_place|waited_taken_again|trials|trials_unlike)$/ { printf "%s=%s ", $1, $2 } END { print "" }'
  lines "$file" > /tmp/pm/lines
  if [ -f /tmp/pm/reference.lines ]; then
    cmp -s /tmp/pm/lines /tmp/pm/reference.lines && echo "  same verdicts and counts" || echo "  DIFFERENT verdicts or counts"
  else
    cp /tmp/pm/lines /tmp/pm/reference.lines; echo "  (reference)"
  fi
done
