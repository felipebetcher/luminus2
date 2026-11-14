#!/bin/sh
# usage: run.sh FILE
exec perl -e 'alarm 60; exec @ARGV' compiler/target/debug/luminus check --root std=tests/std "$1"
