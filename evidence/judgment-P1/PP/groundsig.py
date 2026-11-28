"""Ported declarations whose statement mentions the probe's groundness (FreeTermLifts.Ground),
and those that mention main's Term.Ground. Run as: python3 -I groundsig.py RENAME_MAP_TSV"""
import re
import sys
sys.path.insert(0, "/tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/PP")
import graph
from label import signature_text
g = graph.Graph()
probe, mainG = [], []
for line in open(sys.argv[1], encoding="utf-8"):
    pr, mod, d, f, cat, note, kind = line.rstrip("\n").split("\t")
    if cat not in ("essential", "discharged"):
        continue
    sig = signature_text(g, d)
    if re.search(r"(?<![.\w])Ground\b|FreeTermLifts\.Ground", sig):
        probe.append(d.split(".")[-1] + "(" + mod.replace("Probe.", "") + ")")
    if "Term.Ground" in sig:
        mainG.append(d.split(".")[-1] + "(" + mod.replace("Probe.", "") + ")")
print(len(probe), "statements use the probe's Ground:", " ".join(probe))
print(len(mainG), "statements use main's Term.Ground:", " ".join(mainG))
