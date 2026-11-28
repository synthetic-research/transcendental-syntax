"""Namespace-chain shadowing: a final name `P.NS.x`, with NS a new module namespace, whose `P.x`
is also a final name or a main declaration (inside `namespace P.NS`, `x` then names both).

Run as: python3 -I chainshadow.py RENAME_MAP_TSV MAIN_DECLS_TSV
"""
import sys
NSS = ["UnaryComposites", "Decomposition", "MultiCut", "GeneralMultiCut", "ExplicitRepresentative",
       "TermCategoryBridge", "ReusableObjects", "ClassLinearity", "TermCategory", "FreeTermLifts",
       "PermutationCount"]
finals = set()
for line in open(sys.argv[1], encoding="utf-8"):
    f = line.rstrip("\n").split("\t")[3]
    if f != "-":
        finals.add(f)
main = {}
for line in open(sys.argv[2], encoding="utf-8"):
    m, n = line.rstrip("\n").split("\t")
    main.setdefault(n, m)
for f in sorted(finals):
    parts = f.split(".")
    for i, p in enumerate(parts):
        if p in NSS and i + 1 < len(parts):
            outer = ".".join(parts[:i] + parts[i + 1:])
            hit = []
            if outer in finals:
                hit.append("final")
            if outer in main:
                hit.append("main:" + main[outer])
            if hit:
                print(f.replace("TranscendentalSyntax.", "") + "  ~  " + outer.replace("TranscendentalSyntax.", "") + "  (" + ", ".join(hit) + ")")
            break
