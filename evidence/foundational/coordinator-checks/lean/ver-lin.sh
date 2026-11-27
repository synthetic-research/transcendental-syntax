#!/bin/bash
S=<session scratchpad>
R=/root/research-worktrees/transcendental-syntax
H=d8911b0
cd $R/ver-r01 || exit 1
git fetch -q origin
echo "branch head $(git rev-parse --short origin/research/c3-linear-sector); H tree $(git rev-parse --short $H^{tree}); parent chain: $(git log --format=%h -3 $H | tr '\n' ' '); main ancestor: $(git merge-base --is-ancestor origin/main $H && echo yes || echo NO)"
git diff --stat origin/main $H | tail -3
echo "lakefile diff:"; git diff origin/main $H -- lakefile.toml | grep '^[-+]' | grep -v '^+++\|^---'
git worktree add --detach $R/ver-lin $H > /dev/null 2>&1 || exit 1
cp -a $R/next-main/.lake $R/ver-lin/.lake
cd $R/ver-lin || exit 1
echo "== build start $(date -u +%H:%M)"
lake build Probe 2>&1 | tail -3
echo "sorry/decide/native_decide/axiom in Probe:"; grep -rnE '\b(sorry|native_decide|decide|axiom)\b' Probe/ | grep -v -- '--' | head
lake env lean $S/ver-lin/LinCheck.lean 2>&1 | sed -E 's/\[propext, Classical.choice, Quot.sound\]/[std3]/' > $S/ver-lin/LinCheck.out
echo "check exit $?"; head -c 6000 $S/ver-lin/LinCheck.out
echo "== done $(date -u +%H:%M)"
