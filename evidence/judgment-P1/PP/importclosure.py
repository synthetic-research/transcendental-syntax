"""Transitive project imports of the given modules, read from the source tree of main's reading copy.

Standard library only. Run as: python3 -I importclosure.py MODULE...
"""
import os
import sys

ROOT = "/root/research-worktrees/transcendental-syntax/d2-reading"


def imports(mod):
    path = os.path.join(ROOT, mod.replace(".", "/") + ".lean")
    out = []
    try:
        with open(path, encoding="utf-8") as f:
            for line in f:
                s = line.strip()
                if s.startswith("import "):
                    out.append(s.split()[1])
                elif s and not s.startswith("--") and not s.startswith("import"):
                    if s.startswith("/-") or s.startswith("module") or s.startswith("prelude"):
                        pass
                    break
    except FileNotFoundError:
        pass
    return [m for m in out if m.split(".")[0] in ("TranscendentalSyntax", "Experiments", "Calibration")]


def closure(mods):
    seen, stack = set(), list(mods)
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        stack.extend(imports(m))
    return seen


for m in sys.argv[1:]:
    c = closure([m])
    print(m, len(c) - 1)
