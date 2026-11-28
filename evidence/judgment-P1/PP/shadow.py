"""Shadowing check: final names in the model's namespace whose relative name also names a main
declaration in a namespace that the ported files see by nesting or by `open`.

Run as: python3 -I shadow.py DECLS_TSV MAIN_DECLS_TSV
"""
import sys
sys.path.insert(0, "/tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/PP")
from clash import final

LS = "TranscendentalSyntax.MLL.LocalisedStellar."
SEEN = ["TranscendentalSyntax.MLL.", "TranscendentalSyntax.", "TranscendentalSyntax.SourceStellar.",
        "TranscendentalSyntax.MLL.SitePartition.", "TranscendentalSyntax.MLL.ProofLikeStructure."]
main = {}
for line in open(sys.argv[2], encoding="utf-8"):
    mod, name = line.rstrip("\n").split("\t")
    main.setdefault(name, mod)
for line in open(sys.argv[1], encoding="utf-8"):
    tree, module, name, a, b, kind = line.rstrip("\n").split("\t")
    f = final(module, name)
    if not f or not f.startswith(LS) or ".TermCategory." in f:
        continue
    rel = f[len(LS):]
    hits = [p + rel for p in SEEN if p + rel in main]
    if hits:
        print(f"{rel}\t{module}\t" + ", ".join(f"{h.replace('TranscendentalSyntax.', '')} ({main[h]})" for h in hits))
