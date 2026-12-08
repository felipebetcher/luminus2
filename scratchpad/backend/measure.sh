#!/bin/sh
# The prototype of design.md. Each variant of the lowering of
# examples/binary_search.lus is built twice with `clang -O2` against
# harness.c: as written, and with its facts dropped (the lines marked FACT,
# as `luminus build --no-attributes` would). binary_search_u64.c is built
# the same way. Every build must print the same; then each build's
# instructions retired (median of five runs of /usr/bin/time -l) and the
# assembly of the loop of each variant with its facts.
#
#   measure.sh        builds into build/ beside this file, then measures
set -eu
cd "$(dirname "$0")"
CLANG=${CLANG:-clang}
VARIANTS="straight matched_in_place one_end_of_turn"
mkdir -p build
for variant in $VARIANTS; do
    sed -e '/; FACT/ s/ nuw//g' -e '/; FACT/ s/ inbounds//g' \
        -e '/; FACT/ s/noalias nonnull readonly align 8 //' \
        binary_search_$variant.ll > build/${variant}_bare.ll
    cp binary_search_$variant.ll build/$variant.ll
    for kind in $variant ${variant}_bare; do
        "$CLANG" -O2 -Wno-override-module -DENTRY=lus_count_found -o build/$kind harness.c build/$kind.ll
    done
    "$CLANG" -O2 -Wno-override-module -S -o build/$variant.s build/$variant.ll
done
"$CLANG" -O2 -DENTRY=c_count_found -o build/c harness.c binary_search_u64.c
"$CLANG" -O2 -S -o build/c.s binary_search_u64.c
KINDS="c"
for variant in $VARIANTS; do KINDS="$KINDS $variant ${variant}_bare"; done
for kind in $KINDS; do
    build/$kind > build/$kind.out
    cmp -s build/$kind.out build/c.out || { echo "$kind prints another result than c"; exit 1; }
done
echo "every build prints $(cat build/c.out)"
for kind in $KINDS; do
    for i in 1 2 3 4 5; do
        /usr/bin/time -l build/$kind 2>&1 >/dev/null | awk '/instructions retired/ { print $1 }'
    done | sort -n | sed -n 3p | awk -v k=$kind '{ printf "%-22s %11d instructions retired\n", k, $1 }'
done
for kind in c $VARIANTS; do
    echo "== $kind"
    sed -n '/^_[a-z_]*count_found:/,/^LBB0_[0-9]*:.*%done\|cfi_endproc/p' build/$kind.s
done
