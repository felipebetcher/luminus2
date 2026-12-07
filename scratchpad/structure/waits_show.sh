#!/bin/sh
# Run from the repository root: sh scratchpad/structure/waits_show.sh FIRST LAST [CONTEXT]
# Prints, for the rows FIRST to LAST of waits_marks.tsv, each line of the
# item that names a wait with CONTEXT lines around it (6 by default).
first=$1; last=$2; context=${3:-6}
awk -F'\t' -v a="$first" -v b="$last" 'NR>=a && NR<=b {print NR "\t" $2 "\t" $4}' scratchpad/structure/waits_marks.tsv |
while IFS="$(printf '\t')" read -r row place length; do
  file=compiler/crates/${place%%:*}; start=${place##*:}; end=$((start + length - 1))
  echo "##### $row $place"
  awk -v s="$start" -v e="$end" -v c="$context" '
    NR>=s && NR<=e { line[NR]=$0; if ($0 ~ /Stop::Waits|Refusal::Stuck|Escape::Waits/ && $0 !~ /^ *\/\//) hit[NR]=1 }
    END { for (n=s; n<=e; n++) { show=0; for (k=n-c; k<=n+c; k++) if (hit[k]) show=1; if (show) printf "%d %s\n", n, line[n]; else if (show_prev) print "  ..."; show_prev=show } }' "$file"
done
