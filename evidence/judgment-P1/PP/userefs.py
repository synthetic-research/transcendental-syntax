"""For a main module M, list the modules that import M directly and the constants of M each one references.

Standard library only. Run as: python3 -I userefs.py MODULE
Reads the .ilean files of the products build (main modules there are main c00059e).
"""
import json
import os
import sys

BUILD = "/root/research-worktrees/transcendental-syntax/c3-r00-products/.lake/build/lib/lean"
target = sys.argv[1]
for lib in ("TranscendentalSyntax", "Calibration", "Experiments"):
    for dirpath, _, files in os.walk(os.path.join(BUILD, lib)):
        for fn in files:
            if not fn.endswith(".ilean"):
                continue
            with open(os.path.join(dirpath, fn), encoding="utf-8") as f:
                data = json.load(f)
            direct = [d[0] for d in data.get("directImports", [])]
            if target not in direct:
                continue
            used = set()
            for key in data.get("references", {}):
                k = json.loads(key)
                if "c" in k and k["c"]["m"] == target:
                    used.add(k["c"]["n"].replace("TranscendentalSyntax.SourceStellar.", ""))
            print(data["module"], "|", " ".join(sorted(used)))
