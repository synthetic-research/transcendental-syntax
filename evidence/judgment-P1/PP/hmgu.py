"""Which declarations of the labelled closure take hMGU: their signature (or a `variable` line in
force before them, of the same module) mentions SingleEquationMGUExists, and they use it.

Run as: python3 -I hmgu.py LABELLED_TSV
Approximation: a declaration "takes hMGU" when its own signature text mentions `hMGU`.
"""
import re
import sys
from collections import defaultdict
sys.path.insert(0, "/tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/PP")
import graph
from label import signature_text

g = graph.Graph()
per = defaultdict(lambda: [0, 0])
for line in open(sys.argv[1], encoding="utf-8"):
    pr, mod, d, kind, lab, n = line.rstrip("\n").split("\t")
    sig = signature_text(g, d)
    takes = "hMGU" in sig or "SingleEquationMGUExists" in sig
    per[pr][0] += 1
    if takes:
        per[pr][1] += 1
for pr in sorted(per):
    print(pr, "decls", per[pr][0], "mentioning hMGU in their own signature:", per[pr][1])
