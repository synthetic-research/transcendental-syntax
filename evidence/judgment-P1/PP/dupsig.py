"""Literal-copy check: probe declarations whose signatures are textually equal after removing the
probe prefixes, the declaration's own name, docstrings, and whitespace.

Run as: python3 -I dupsig.py
"""
import re
import sys
from collections import defaultdict
sys.path.insert(0, "/tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/PP")
import graph

PREF = re.compile(r"\b(bt_|bb_|dc_|mc_|er_|k3_|gm_|d4_|coR_)")
g = graph.Graph()
groups = defaultdict(list)
cache = {}
for d, mod in g.decl_module.items():
    if d.startswith("_private") or g.kind[d] not in ("theorem", "def", "abbrev"):
        continue
    src = g.module_source[mod]
    if src not in cache:
        with open(src, encoding="utf-8") as f:
            cache[src] = f.read().split("\n")
    lines = cache[src]
    a, b = g.decl_range[d]
    text = "\n".join(lines[a - 1:b])
    text = re.sub(r"/--.*?-/", "", text, flags=re.S)
    m = re.search(r"\b(theorem|def|abbrev)\s+(\S+)", text)
    if not m:
        continue
    rest = text[m.end():]
    cut = rest.find(":=")
    sig = rest if cut < 0 else rest[:cut]
    sig = PREF.sub("", sig)
    sig = re.sub(r"\s+", " ", sig).strip()
    if len(sig) < 25:
        continue
    groups[sig].append(d)
for sig, ds in groups.items():
    if len(ds) > 1:
        print(" | ".join(x.replace("TranscendentalSyntax.", "") + "(" + g.decl_module[x].replace("Probe.", "") + ")" for x in ds))
