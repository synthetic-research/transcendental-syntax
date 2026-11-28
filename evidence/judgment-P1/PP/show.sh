#!/bin/sh
# usage: show.sh NAME [maxlines]  -- print the source of each probe declaration whose name ends with NAME
n="$1"; max="${2:-60}"
awk -F'\t' -v n="$n" '{k=$3; if (k==n || substr(k, length(k)-length(n)) == "." n) print $1"\t"$2"\t"$3"\t"$4"\t"$5}' /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/PP/decls.tsv | while IFS="$(printf '\t')" read -r tree mod name a b; do
  f=/root/research-worktrees/transcendental-syntax/c3-r00-$tree/$(echo "$mod" | sed 's#\.#/#g').lean
  echo "### $name  ($mod, lines $a-$b)"
  end=$b; lim=$((a+max-1)); [ $end -gt $lim ] && end=$lim
  sed -n "${a},${end}p" "$f"
done
