"""Clash check for the promotion's final names.

Standard library only. Run as: python3 -I clash.py DECLS_TSV MAIN_DECLS_TSV [RENAMES_TSV]

DECLS_TSV is graph.py's `decls` output (tree, module, name, first, last, kind); MAIN_DECLS_TSV is
maindecls.py's output (module, name). RENAMES_TSV, optional, has lines `probe full name<TAB>final
full name` that override the rule below for single declarations.

The rule, applied to every probe declaration:
- the namespace: L1's and L2's `ProbeR00`, and L3's `MLL.R00Obstructions`, become the model's
  namespace `TranscendentalSyntax.MLL.LocalisedStellar`; L4's `ProbeFamM` becomes
  `TranscendentalSyntax.MLL.LocalisedStellar.TermCategory`; L3's `SourceStellar.R00Obstructions`
  (Lemma CL) becomes `TranscendentalSyntax.SourceStellar`; `SourceStellar.FreeTermLifts` stays;
  `Probe.PermutationCount`'s declarations go to `TranscendentalSyntax.PermutationCount`;
- the probe prefixes `bt_`, `bb_`, `dc_`, `mc_`, `er_`, `k3_`, `gm_` are dropped from every
  component of the name.
Prints the declarations whose final name is a main declaration, and the groups of probe
declarations that share a final name.
"""
import re
import sys
from collections import defaultdict

NS = [
    ("TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00.", "TranscendentalSyntax.MLL.LocalisedStellar."),
    ("TranscendentalSyntax.MLL.ProbeR00.", "TranscendentalSyntax.MLL.LocalisedStellar."),
    ("TranscendentalSyntax.MLL.ProbeFamM.", "TranscendentalSyntax.MLL.LocalisedStellar.TermCategory."),
    ("TranscendentalSyntax.SourceStellar.R00Obstructions.", "TranscendentalSyntax.SourceStellar."),
    ("TranscendentalSyntax.SourceStellar.FreeTermLifts.", "TranscendentalSyntax.SourceStellar.FreeTermLifts."),
]
PREFIX = re.compile(r"^(bt_|bb_|dc_|mc_|er_|k3_|gm_)")


def final(module, name):
    if name.startswith("_private"):
        return None
    if module == "Probe.PermutationCount":
        short = name.replace("TranscendentalSyntax.MLL.R00Obstructions.", "")
        out = "TranscendentalSyntax.PermutationCount." + short
    else:
        out = name
        if name.startswith("TranscendentalSyntax.MLL.R00Obstructions."):
            out = name.replace("TranscendentalSyntax.MLL.R00Obstructions.",
                               "TranscendentalSyntax.MLL.LocalisedStellar.", 1)
        for old, new in NS:
            if name.startswith(old):
                out = new + name[len(old):]
                break
    parts = out.split(".")
    return ".".join(PREFIX.sub("", p) for p in parts)


def main(argv):
    decls = [line.rstrip("\n").split("\t") for line in open(argv[1], encoding="utf-8")]
    main_names = defaultdict(set)
    for line in open(argv[2], encoding="utf-8"):
        mod, name = line.rstrip("\n").split("\t")
        main_names[name].add(mod)
    renames = {}
    if len(argv) > 3:
        for line in open(argv[3], encoding="utf-8"):
            if line.strip() and not line.startswith("#"):
                a, b = line.rstrip("\n").split("\t")[:2]
                renames[a] = b
    targets = defaultdict(list)
    for tree, module, name, first, last, kind in decls:
        f = renames.get(name) or final(module, name)
        if f is None or f == "-":
            continue
        targets[f].append((module, name, kind))
    print("## Final names that are main declarations")
    n = 0
    for f in sorted(targets):
        if f in main_names:
            for module, name, kind in targets[f]:
                n += 1
                print(f"{f}\t{kind}\t{module}\t{name}\tMAIN: {', '.join(sorted(main_names[f]))}")
    print(f"## {n} clashes with main")
    print("## Final names shared by several probe declarations")
    m = 0
    for f in sorted(targets):
        if len(targets[f]) > 1:
            m += 1
            print(f + "\t" + " | ".join(f"{mod}:{name}({kind})" for mod, name, kind in targets[f]))
    print(f"## {m} internal clashes")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
