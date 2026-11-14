#!/bin/sh
# usage: run.sh FILE [root]
R=${2:-tests/std}
compiler/target/debug/luminus check --root std=$R "$1" 2>&1 | head -${3:-10} &
pid=$!
( sleep 60; kill $pid 2>/dev/null ) &
wait $pid
