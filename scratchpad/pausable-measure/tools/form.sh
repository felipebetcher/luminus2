#!/bin/bash
# form.sh [ARGUMENTS OF convert_evaluate.py]: evaluate.rs as commit 701f8dd2
# has it, converted with the arguments, formatted.
set -e -o pipefail
here=$(cd "$(dirname "$0")" && pwd)
root="$here/../../.."
git -C "$root" show 701f8dd2:compiler/crates/luminus_checker/src/evaluate.rs > "$root/compiler/crates/luminus_checker/src/evaluate.rs"
cd "$here/.."
python3 convert_evaluate.py "$@"
cd "$root/compiler" && PATH="$HOME/.cargo/bin:$PATH" cargo fmt -p luminus_checker
