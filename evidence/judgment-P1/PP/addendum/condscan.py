"""Ported declarations whose statement mentions a statement proposition or a statement-typed
section variable, but which the rename map does not mark as discharged.
Run as: python3 -I condscan.py RENAME_MAP_FINAL_TSV"""
import re
import sys
sys.path.insert(0, "/tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/PP")
import graph
from label import signature_text
g = graph.Graph()
first = True
for line in open(sys.argv[1], encoding="utf-8"):
    if first:
        first = False
        continue
    pr, mod, d, f, cat, note, kind = line.rstrip("\n").split("\t")
    if cat not in ("essential",):
        continue
    sig = signature_text(g, d)
    body = re.sub(r"^.*?\b(theorem|def|noncomputable def|abbrev|structure)\s+\S+", "", sig, count=1, flags=re.S)
    if re.search(r"Statement\b|D4Unique|\bhM hBij hFun\b|\(hM\b|\(hBij\b|\(hCtx\b|\(hR\b", body):
        print(pr, d.split(".")[-1], kind, "|", re.sub(r"\s+", " ", body)[:150])
