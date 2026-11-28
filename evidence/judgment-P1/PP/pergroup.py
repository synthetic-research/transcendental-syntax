"""Per headline group: the standalone closure (declarations, declaration lines, probe modules) and
the main-library modules it references directly. Run as: python3 -I pergroup.py HEADS_TSV"""
import sys
from collections import defaultdict
sys.path.insert(0, "/tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/PP")
import graph
g = graph.Graph()
groups, order = defaultdict(list), []
for line in open(sys.argv[1], encoding="utf-8"):
    if not line.strip() or line.startswith("#"):
        continue
    grp, name = line.rstrip("\n").split("\t")
    if grp not in groups:
        order.append(grp)
    groups[grp].extend(g.resolve(name))
for grp in order:
    seen, main = g.closure(groups[grp])
    mods = defaultdict(int)
    lines = 0
    for d in seen:
        mods[g.decl_module[d].replace("Probe.", "")] += 1
        a, b = g.decl_range[d]
        lines += b - a + 1
    mm = sorted({m.replace("TranscendentalSyntax.", "TS.").replace("Experiments.LocalisedStellar.", "LS.") for m, _ in main})
    print(f"== {grp}: {len(seen)} decls, {lines} decl lines; probe modules: " + ", ".join(f"{m} {n}" for m, n in sorted(mods.items())))
    print(f"   main modules referenced ({len(mm)}): " + " ".join(mm))
