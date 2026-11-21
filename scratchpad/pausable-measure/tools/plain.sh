#!/bin/bash
# plain.sh: the checker as plain code, for the build of plain code without
# records: evaluate.rs as commit 701f8dd2 has it, convert.rs and
# arithmetic.rs as commit 51d33f24 has them (the comparison before its
# start form), and no `WAIT` branch in the rules. `plain.sh restore` puts
# the files of HEAD back.
set -e -o pipefail
here=$(cd "$(dirname "$0")" && pwd)
root="$here/../../.."
source="$root/compiler/crates/luminus_checker/src"
files=(evaluate.rs convert.rs arithmetic.rs waiting.rs features/mod.rs features/conversion.rs)
if [ "$1" = restore ]; then
  for file in "${files[@]}"; do git -C "$root" checkout -- "compiler/crates/luminus_checker/src/$file"; done
  exit 0
fi
git -C "$root" show 701f8dd2:compiler/crates/luminus_checker/src/evaluate.rs > "$source/evaluate.rs"
for file in convert.rs arithmetic.rs; do
  git -C "$root" show "51d33f24:compiler/crates/luminus_checker/src/$file" > "$source/$file"
done
python3 - "$source" <<'EOF'
import sys
for name in ["waiting.rs", "features/mod.rs", "features/conversion.rs"]:
    path = f"{sys.argv[1]}/{name}"
    lines, out, skip = open(path).read().split("\n"), [], None
    for line in lines:
        if skip is not None:
            if line == skip + "}":
                skip = None
            continue
        stripped = line.strip()
        if stripped in ("if WAIT {", "if crate::waiting::WAIT {"):
            skip = line[: len(line) - len(line.lstrip())]
            continue
        out.append(line)
    open(path, "w").write("\n".join(out))
EOF
