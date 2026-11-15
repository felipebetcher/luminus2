#!/bin/sh
# Every `external` of library/ has one row in the tables of model/README.md,
# and every name a row gives is an external of library/. Every polarity a
# `#[polarity(T = p)]` before an external states has one row of the table
# of polarities, whose header starts with `Former`, by its file, its former
# and its binder, and every row of it is a polarity stated. It fails and
# says which where any of these is not so.
#
#   sh model/rows.sh            the working tree
#   sh model/rows.sh --staged   what is staged, which is what a commit holds
#   sh model/rows.sh --count    the count of each file, by kind and statement
#
# An external is the name after the keyword `external` and before its `:`,
# with the comments taken out. A table of rows is one whose header starts with
# `External` and has a column `Kind`; the first cell of a row names its
# externals, each in backquotes. A name is an external of a file that the
# heading of its section names; `logical.make` is `make` of `logical.lus`,
# which the row writes where two files of the section have the name.
#
# Time: O(the bytes of library/ and of the README).
set -e
cd "$(dirname "$0")/.."
staged=no
count=no
for argument in "$@"; do
    case "$argument" in
    --staged) staged=yes ;;
    --count) count=yes ;;
    *) echo "rows.sh: unknown argument $argument" >&2; exit 2 ;;
    esac
done

show() {
    if [ "$staged" = yes ]; then git show ":$1"; else cat "$1"; fi
}
if [ "$staged" = yes ]; then
    files=$(git ls-files -- 'library/*.lus')
else
    files=$(ls library/*.lus)
fi

{
    for file in $files; do
        show "$file" | awk -v file="${file#library/}" '
            { sub(/\/\/.*/, ""); text = text " " $0 }
            END {
                all = text
                while (match(text, /(^|[^A-Za-z0-9_])external[ \t]+[A-Za-z_][A-Za-z0-9_]*[ \t]*:/)) {
                    found = substr(text, RSTART, RLENGTH)
                    text = substr(text, RSTART + RLENGTH)
                    sub(/^.*external[ \t]+/, "", found)
                    sub(/[ \t]*:$/, "", found)
                    print "external\t" file "\t" found
                }
                # Each `polarity(...)` with the external its list of
                # attributes stands before, other attributes of the list
                # and `public` around them.
                rest = all
                while (match(rest, /#\[[^]]*polarity\([^)]*\)[^]]*\][ \t]*(public[ \t]+)?external[ \t]+[A-Za-z_][A-Za-z0-9_]*/)) {
                    found = substr(rest, RSTART, RLENGTH)
                    rest = substr(rest, RSTART + RLENGTH)
                    former = found
                    sub(/^.*external[ \t]+/, "", former)
                    arguments = found
                    sub(/^.*polarity\(/, "", arguments)
                    sub(/\).*$/, "", arguments)
                    count = split(arguments, pair, ",")
                    for (i = 1; i <= count; i++) {
                        binder = pair[i]; polarity = pair[i]
                        sub(/=.*/, "", binder); sub(/^.*=/, "", polarity)
                        gsub(/[ \t]/, "", binder); gsub(/[ \t]/, "", polarity)
                        print "polarity\t" file "\t" former "\t" binder "\t" polarity
                    }
                }
            }'
    done
    echo "readme"
    show model/README.md
} | awk -v count="$count" '
    function trim(s) { gsub(/^[ \t]+|[ \t]+$/, "", s); return s }
    function fail(message) { print "model/README.md:" line ": " message > "/dev/stderr"; failed = 1 }
    !reading && $0 == "readme" { reading = 1; line = 0; next }
    !reading && $0 ~ /^polarity\t/ {
        split($0, field, "\t")
        polarity_key = field[2] SUBSEP field[3] SUBSEP field[4]
        stated[polarity_key] = field[5]
        polarities[++stateds] = polarity_key
        next
    }
    !reading {
        split($0, field, "\t")
        externals[field[2], field[3]] = 1
        order[++total] = field[2] SUBSEP field[3]
        next
    }
    { line++ }
    /^## / {
        polarity_table = 0
        delete section; sections = 0
        heading = $0
        while (match(heading, /`[a-z_]+\.lus`/)) {
            section[substr(heading, RSTART + 1, RLENGTH - 2)] = 1; sections++
            heading = substr(heading, RSTART + RLENGTH)
        }
        table = 0
        next
    }
    /^\|/ && polarity_table {
        cells = split($0, cell, "|")
        if (header) { header = 0; next }
        # `file.Former`, `T`, and the polarity.
        former = trim(cell[2]); binder = trim(cell[3]); polarity = trim(cell[4])
        gsub(/`/, "", former); gsub(/`/, "", binder)
        file = former; sub(/\..*/, "", file); sub(/^[^.]*\./, "", former)
        polarity_key = file ".lus" SUBSEP former SUBSEP binder
        if (!(polarity_key in stated)) { fail("`" file "." former "` states no polarity of `" binder "`"); next }
        if (stated[polarity_key] != polarity) { fail("`" file "." former "` states `" binder "` " stated[polarity_key] ", not " polarity); next }
        if (polarity_key in polarity_rows) { fail("`" file "." former "` has a second row for `" binder "`"); next }
        polarity_rows[polarity_key] = 1
        next
    }
    /^\|/ {
        cells = split($0, cell, "|")
        if (!table && trim(cell[2]) == "Former") {
            polarity_table = 1
            header = 1
            next
        }
        if (!table && trim(cell[2]) == "External") {
            kind = 0; statement = 0
            for (i = 2; i < cells; i++) {
                if (trim(cell[i]) == "Kind") kind = i
                if (trim(cell[i]) == "Statement") statement = i
            }
            table = kind > 0
            header = 1
            next
        }
        if (!table) next
        if (header) { header = 0; next }
        names = cell[2]
        rowkind = trim(cell[kind])
        rowstatement = statement ? trim(cell[statement]) : ""
        sub(/[,:].*/, "", rowstatement)
        while (match(names, /`[^`]+`/)) {
            name = substr(names, RSTART + 1, RLENGTH - 2)
            names = substr(names, RSTART + RLENGTH)
            file = ""
            if (match(name, /^[a-z_]+\./) && ((prefix = substr(name, 1, RLENGTH - 1) ".lus") in section)) {
                if ((prefix, substr(name, RLENGTH + 1)) in externals) {
                    file = prefix; name = substr(name, RLENGTH + 1)
                }
            } else {
                hits = 0
                for (f in section) if ((f, name) in externals) { hits++; file = f }
                if (hits > 1) { fail("`" name "` is an external of more than one file of the section: write it as file.name"); continue }
            }
            if (file == "") { fail("`" name "` is no external of " (sections ? "the files of its section" : "a file: its section names none")); continue }
            if ((file, name) in rows) { fail("`" name "` of " file " has a second row"); continue }
            rows[file, name] = 1
            kinds[file, name] = rowkind
            statements[file, name] = rowstatement
        }
        next
    }
    { table = 0; polarity_table = 0 }
    END {
        for (i = 1; i <= stateds; i++) if (!(polarities[i] in polarity_rows)) {
            split(polarities[i], part, SUBSEP)
            print "library/" part[1] ": `" part[2] "` states `" part[3] "` " stated[polarities[i]] " and has no row of polarity in model/README.md" > "/dev/stderr"
            failed = 1
        }
        for (i = 1; i <= total; i++) if (!(order[i] in rows)) {
            split(order[i], key, SUBSEP)
            print "library/" key[1] ": `" key[2] "` has no row in model/README.md" > "/dev/stderr"
            failed = 1
        }
        if (failed) {
            print "model/CLAUDE.md says what an external owes the model." > "/dev/stderr"
            exit 1
        }
        if (count != "yes") exit 0
        print "| | Externals | Names | The checker | Assumed | same | less | none |"
        print "|---|---|---|---|---|---|---|---|"
        for (i = 1; i <= total; i++) {
            split(order[i], key, SUBSEP)
            f = key[1]
            if (!(f in seen)) { seen[f] = 1; files[++nfiles] = f }
            n[f]++; n["all"]++
            k = kinds[order[i]]
            s = statements[order[i]]
            column = k == "name" ? "names" : k == "the checker" ? "checker" : "assumed"
            n[f, column]++; n["all", column]++
            if (column == "assumed") { n[f, s]++; n["all", s]++ }
            if (s == "less" || s == "none") listed[s] = listed[s] (listed[s] == "" ? "" : ", ") "`" key[2] "` of " f
        }
        files[++nfiles] = "all"
        for (j = 1; j <= nfiles; j++) {
            f = files[j]
            printf "| %s | %d | %s | %s | %s | %s | %s | %s |\n", (f == "all" ? "all" : "`" f "`"), n[f],
                n[f, "names"] + 0, n[f, "checker"] + 0, n[f, "assumed"] + 0, n[f, "same"] + 0, n[f, "less"] + 0, n[f, "none"] + 0
        }
        print ""
        print "Less: " listed["less"] "."
        print ""
        print "None: " listed["none"] "."
    }'
