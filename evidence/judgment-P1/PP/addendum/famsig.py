"""Ported declarations whose statements mention K3's list presentation (InM, IsUnary, FamHom, the
fields .φ/.t) or L4's (M, OneVar, Hom), per PR; and the text occurrences of `.φ`/`.t`/`FamHom`/`InM`
in each probe file. Run as: python3 -I famsig.py RENAME_MAP_FINAL_TSV"""
import re
import sys
from collections import defaultdict
sys.path.insert(0, "/tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/PP")
import graph
from label import signature_text
g = graph.Graph()
pat = {"InM": r"\bInM\b", "IsUnary": r"\bIsUnary\b", "FamHom": r"\bFamHom\b",
       "fields": r"\.(φ|t)\b"}
per = defaultdict(lambda: defaultdict(list))
first = True
for line in open(sys.argv[1], encoding="utf-8"):
    if first:
        first = False
        continue
    pr, mod, d, f, cat, note, kind = line.rstrip("\n").split("\t")
    if cat not in ("essential", "discharged"):
        continue
    sig = signature_text(g, d)
    for k, p in pat.items():
        if re.search(p, sig):
            per[pr][k].append(f.split(".")[-1])
for pr in sorted(per, key=lambda s: (s[0], int(s[1:]))):
    print(pr, "; ".join(f"{k}: {len(v)}" for k, v in per[pr].items()))
print("--- occurrences in the probe sources")
for mod, src in sorted(g.module_source.items()):
    text = open(src, encoding="utf-8").read()
    counts = {k: len(re.findall(p, text)) for k, p in pat.items()}
    if any(counts.values()):
        print(mod.replace("Probe.", ""), counts)
