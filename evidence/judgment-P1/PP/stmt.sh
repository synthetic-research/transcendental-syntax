#!/bin/sh
# usage: stmt.sh NAME...  -- print each probe declaration's docstring and statement, up to its ':='
for n in "$@"; do
awk -F'\t' -v n="$n" '{k=$3; if (k==n || substr(k, length(k)-length(n)) == "." n) print $1"\t"$2"\t"$3"\t"$4"\t"$5}' /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/PP/decls.tsv | while IFS="$(printf '\t')" read -r tree mod name a b; do
  f=/root/research-worktrees/transcendental-syntax/c3-r00-$tree/$(echo "$mod" | sed 's#\.#/#g').lean
  echo "### $(echo $name | sed 's/^TranscendentalSyntax\.//')  [$mod:$a]"
  awk -v a="$a" -v b="$b" 'NR>=a && NR<=b { print; if (seen && index($0, ":=")) exit; if ($0 ~ /^(theorem|def|noncomputable def|abbrev|structure|inductive|lemma|instance)/ || $0 ~ /^(private |protected )/) seen=1; if (seen && index($0, ":=")) exit }' "$f"
done
done
