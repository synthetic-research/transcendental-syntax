#!/bin/bash
# usage: run_side.sh WORKTREE [GateHashes.lean arguments...]
# Runs GateHashes.lean against WORKTREE's build, read-only: LEAN_PATH points at the worktree's
# .lake/build/lib/lean, the toolchain is the one its lean-toolchain file names, and lean runs in this
# folder, so nothing is written in the worktree. No lake, no build.
set -u
wt=$1; shift
here=$(cd "$(dirname "$0")" && pwd)
tc=$(cat "$wt/lean-toolchain")
tcdir=$(echo "$tc" | sed 's#/#--#; s#:#---#')
lean=$HOME/.elan/toolchains/$tcdir/bin/lean
[ -x "$lean" ] || { echo "no toolchain $tcdir for $wt"; exit 2; }
[ -d "$wt/.lake/build/lib/lean" ] || { echo "no build in $wt"; exit 2; }
cd "$here" || exit 2
LEAN_SYSROOT="$HOME/.elan/toolchains/$tcdir" LEAN_PATH="$wt/.lake/build/lib/lean${GATE_EXTRA_PATH:+:$GATE_EXTRA_PATH}" exec "$lean" --run GateHashes.lean "$@"
