"""Per PR: the main-library modules that the PR's ported declarations reference directly, and the
other PRs they reference (from the .ilean reference graph).

Run as: python3 -I prmainrefs.py RENAME_MAP_TSV
"""
import sys
from collections import defaultdict
sys.path.insert(0, "/tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/PP")
import graph

g = graph.Graph()
pr_of, cat_of = {}, {}
for line in open(sys.argv[1], encoding="utf-8"):
    pr, mod, d, f, cat, note, kind = line.rstrip("\n").split("\t")
    pr_of[d] = pr
    cat_of[d] = cat
mains = defaultdict(set)
deps = defaultdict(set)
for d, pr in pr_of.items():
    if cat_of[d] in ("replaceable", "inlined"):
        continue
    probe, main = g.deps(d)
    for m, n in main:
        mains[pr].add(m.replace("TranscendentalSyntax.", "TS.").replace("Experiments.LocalisedStellar.", "LS."))
    for p in probe:
        q = pr_of.get(p)
        if q and q != pr:
            deps[pr].add(q)
for pr in sorted(mains | deps.keys() if False else set(mains) | set(deps)):
    print(f"{pr}\tneeds PRs: {' '.join(sorted(deps[pr])) or '-'}")
    print(f"\tmain modules ({len(mains[pr])}): {' '.join(sorted(mains[pr]))}")
