"""Ported statements that mention FamHom's fields (.φ, .t, .typed) or its own operations, and the
FamHom API declarations themselves. Run as: python3 -I famfields.py RENAME_MAP_FINAL_TSV"""
import re
import sys
sys.path.insert(0, "/tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/PP")
import graph
from label import signature_text
g = graph.Graph()
first = True
fields, api = [], []
for line in open(sys.argv[1], encoding="utf-8"):
    if first:
        first = False
        continue
    pr, mod, d, f, cat, note, kind = line.rstrip("\n").split("\t")
    if cat not in ("essential", "discharged"):
        continue
    if ".FamHom." in d or d.endswith(".FamHom"):
        api.append(pr + ":" + f.split("LocalisedStellar.")[-1])
        continue
    sig = signature_text(g, d)
    if re.search(r"\.(φ|t|typed)\b", sig) and "FamHom" in sig:
        fields.append(pr + ":" + f.split("LocalisedStellar.")[-1])
print(len(fields), "statements using FamHom's fields:", " ".join(fields))
print(len(api), "FamHom API declarations:", " ".join(api))
