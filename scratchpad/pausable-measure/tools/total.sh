#!/bin/sh
# total.sh FILE: the totals of the checker's measure lines (measure.rs).
awk -F'\t' '$1 == "measure" { blocks++; for (i = 2; i <= NF; i++) { split($i, f, "="); if (f[1] == "crossings_so_far") { if (f[2] > cross) cross = f[2] } else total[f[1]] += f[2] } }
  END { print "blocks", blocks; for (n in total) print n, total[n]; print "crossings", cross }' "$1" | sort
