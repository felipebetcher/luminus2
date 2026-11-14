#!/bin/zsh
cd scratchpad/foundation/audit/decisions/changes
perl -e 'alarm 60; exec @ARGV' compiler/target/debug/luminus check --root std=tests/std "$@" 2>&1 | head -30
echo "rc=${pipestatus[1]}"
