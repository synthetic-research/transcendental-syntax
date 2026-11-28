"""The rename map of the promotion: research full name -> final full name, for every declaration of
the labelled closure, with the category of each.

Standard library only. Run as:
  python3 -I renames.py LABELLED_TSV REPLACEABLE_TSV OVERRIDES_TSV MAIN_DECLS_TSV OUT_TSV

Categories (column 5 of OUT_TSV):
- essential: ported, under the final name;
- inlined: a statement proposition, written out in the theorems that used it;
- discharged: a conditional `_of` form whose statement hypothesis is proved; ported, its
  hypothesis instantiated, under the final name (the wrapper's name when there is one);
- merged: an unconditional wrapper of a discharged form; its name goes to that form;
- replaceable: a copy, dropped for the declaration named in column 6.
OVERRIDES_TSV: `research name suffix<TAB>final full name` (applied after the rules).
Prints the clashes of the final names with main and among themselves.
"""
import re
import sys
from collections import defaultdict

sys.path.insert(0, "/tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/PP")
import graph  # noqa: E402
from label import signature_text  # noqa: E402

NS = [
    ("TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00.", "TranscendentalSyntax.MLL.LocalisedStellar."),
    ("TranscendentalSyntax.MLL.ProbeR00.", "TranscendentalSyntax.MLL.LocalisedStellar."),
    ("TranscendentalSyntax.MLL.ProbeFamM.", "TranscendentalSyntax.MLL.TermCategory."),
    ("TranscendentalSyntax.SourceStellar.R00Obstructions.", "TranscendentalSyntax.SourceStellar."),
    ("TranscendentalSyntax.SourceStellar.FreeTermLifts.", "TranscendentalSyntax.SourceStellar.FreeTermLifts."),
    ("TranscendentalSyntax.MLL.R00Obstructions.", "TranscendentalSyntax.MLL.LocalisedStellar."),
]
PREFIX = [(re.compile(r"^(bt_|bb_|dc_|mc_|er_|k3_|gm_|d4_)"), ""),
          (re.compile(r"^d4(?=[A-Z])"), ""),
          (re.compile(r"^coR_"), "tripleCopy_")]
STATEMENT_DEFS = {"TheoremN2", "TheoremN2General", "TheoremN2GeneralOneUnion", "D4Unique"}
HYP = re.compile(r"\(\s*[^():]*:\s*[A-Za-z.]*(Statement|D4Unique)\b")


PREFIX_NS = [("bt_Cat", "CategoryData", None), ("bt_Transfer", "FullyFaithfulTransfer", None),
             ("k3_", "UnaryComposites", ""), ("dc_", "Decomposition", ""),
             ("mc_", "MultiCut", ""), ("gm_", "GeneralMultiCut", ""),
             ("er_", "ExplicitRepresentative", ""), ("bt_", "TermCategoryBridge", ""),
             ("bb_", "TermCategoryBridge", ""), ("d4_", "ReusableObjects", ""),
             ("coR_", "ReusableObjects", "coassoc_")]
CL_NS = "TranscendentalSyntax.SourceStellar.R00Obstructions."


def base_final(module, name):
    """Rules R1 and R2: the namespaces, and the probe prefixes as module namespaces."""
    if module == "Probe.PermutationCount":
        return "TranscendentalSyntax.PermutationCount." + name.replace(
            "TranscendentalSyntax.MLL.R00Obstructions.", "")
    if name.startswith(CL_NS):
        return "TranscendentalSyntax.SourceStellar.ClassLinearity." + name[len(CL_NS):]
    out = name
    for old, new in NS:
        if name.startswith(old):
            head, rest = new, name[len(old):]
            first, _, tail = rest.partition(".")
            if first in ("bt_Cat", "bt_Transfer"):  # the model-free transfer core: main library
                core = "CategoryData" if first == "bt_Cat" else "FullyFaithfulTransfer"
                return "TranscendentalSyntax." + core + ("." + tail if tail else "")
            for pre, ns, rep in PREFIX_NS:
                if first.startswith(pre):
                    if rep is None:  # a renamed structure: its namespace follows it
                        first = ns
                    else:
                        first = ns + "." + rep + first[len(pre):]
                    break
            else:
                if re.match(r"^d4[A-Z]", first):
                    first = "ReusableObjects." + first[2].lower() + first[3:]
            out = head + first + ("." + tail if tail else "")
            break
    return out


def main(argv):
    g = graph.Graph()
    rows = [line.rstrip("\n").split("\t") for line in open(argv[1], encoding="utf-8")]
    repl = {}
    for line in open(argv[2], encoding="utf-8"):
        if line.strip() and not line.startswith("#"):
            a, b = line.rstrip("\n").split("\t")[:2]
            for d in g.resolve(a):
                repl[d] = b
    over = {}
    for line in open(argv[3], encoding="utf-8"):
        if line.strip() and not line.startswith("#"):
            a, b = line.rstrip("\n").split("\t")[:2]
            r = g.resolve(a)
            if len(r) != 1:
                print(f"OVERRIDE RESOLVE {a}: {r}", file=sys.stderr)
            for d in r:
                over[d] = b
    main_names = {}
    for line in open(argv[4], encoding="utf-8"):
        mod, name = line.rstrip("\n").split("\t")
        main_names.setdefault(name, mod)
    closure = {r[2]: r for r in rows}
    out = {}
    # first pass: categories and base names
    for d, (pr, mod, _, kind, lab, n) in closure.items():
        short = d.split(".")[-1]
        if d in repl:
            out[d] = ["-", "replaceable", repl[d]]
            continue
        if kind in ("def", "abbrev") and (short.endswith("Statement") or short in STATEMENT_DEFS):
            out[d] = ["-", "inlined", ""]
            continue
        sig = signature_text(g, d) if kind == "theorem" else ""
        cond = bool(HYP.search(sig)) or short.endswith("_of_D4Unique")
        f = base_final(mod, d)
        if cond:
            stem = re.sub(r"(_of_D4Unique|_of)$", "", f)
            out[d] = [stem, "discharged", ""]
        else:
            out[d] = [f, "essential", ""]
    # wrappers: an essential declaration whose final name equals a discharged form's stem
    stems = defaultdict(list)
    for d, (f, cat, _) in out.items():
        if cat == "discharged":
            stems[f].append(d)
    for d, (f, cat, _) in list(out.items()):
        if cat == "essential" and f in stems:
            out[d] = ["-", "merged", ", ".join(x.split(".")[-1] for x in stems[f])]
    # overrides
    for d, f in over.items():
        if d in out:
            cat = out[d][1]
            if f == "-":
                out[d] = ["-", "merged" if cat in ("essential", "discharged") else cat, out[d][2]]
            else:
                out[d][0] = f
    with open(argv[5], "w", encoding="utf-8") as fo:
        for d in sorted(out, key=lambda x: (closure[x][0], closure[x][1], x)):
            pr, mod, _, kind, lab, n = closure[d]
            f, cat, note = out[d]
            fo.write(f"{pr}\t{mod}\t{d}\t{f}\t{cat}\t{note}\t{kind}\n")
    # clash checks
    finals = defaultdict(list)
    for d, (f, cat, _) in out.items():
        if f != "-":
            finals[f].append(d)
    print("## exact clashes with main")
    for f in sorted(finals):
        if f in main_names:
            print(f"{f}\t{main_names[f]}\t{finals[f]}")
    print("## internal clashes")
    for f in sorted(finals):
        if len(finals[f]) > 1:
            print(f"{f}\t{finals[f]}")
    print("## shadowing (relative name of a model declaration seen through MLL, the root, SourceStellar or SitePartition)")
    LS = "TranscendentalSyntax.MLL.LocalisedStellar."
    SEEN = ["TranscendentalSyntax.MLL.", "TranscendentalSyntax.", "TranscendentalSyntax.SourceStellar.",
            "TranscendentalSyntax.MLL.SitePartition."]
    for f in sorted(finals):
        if f.startswith(LS) and ".TermCategory." not in f:
            rel = f[len(LS):]
            hits = [p + rel for p in SEEN if p + rel in main_names]
            if hits:
                print(f"{rel}\t{hits}")
    cats = defaultdict(int)
    for d, (f, cat, _) in out.items():
        cats[cat] += 1
    print("## categories", dict(cats))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
