"""Closure of the chosen headline set, each declaration labelled, and sized per proposed PR.

Standard library only. Run as: python3 -I label.py HEADLINES_TSV REPLACEABLE_TSV PRMAP_TSV [OUT_TSV]

HEADLINES_TSV: lines `group<TAB>probe name suffix` (the headline theorems and fixtures to promote).
REPLACEABLE_TSV: lines `probe name suffix<TAB>replacement` (probe copies dropped for a library or
  sibling declaration).
PRMAP_TSV: lines `probe module<TAB>PR`; a module may be split: `probe module:decl suffix<TAB>PR`
  takes precedence for that declaration.

Labels:
- scaffold: a `…Statement` proposition, N2's statement definitions, `D4Unique`, a theorem whose
  signature takes a statement proposition as a hypothesis (the `_of` forms), or a conditional
  `…_of_D4Unique` form. These are inlined or discharged in the port.
- replaceable: listed in REPLACEABLE_TSV.
- essential: every other declaration of the closure.
- implicit: outside the reference closure but used without a syntactic reference (the instance and
  the `@[simp]` lemmas of ported modules), added by hand below.
"""
import os
import re
import sys
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import graph  # noqa: E402

STATEMENT_DEFS = {"TheoremN2", "TheoremN2General", "TheoremN2GeneralOneUnion", "D4Unique"}
IMPLICIT = [
    # used through `Classical.epsilon` in `payloadAt`; instance resolution leaves no reference
    "MLL.ProbeR00.instNonemptyTermSignature_probe",
    # `@[simp]` lemmas of ported modules: bare `simp` may use them
    "FreeTermLifts.subtermAt_var_cons",
    "ProbeFamM.inst_branchTerm",
    "ProbeFamM.Hom.id_att",
    "ProbeFamM.Hom.id_term",
]


def read_pairs(path):
    out = []
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.rstrip("\n")
            if not line.strip() or line.startswith("#"):
                continue
            out.append(line.split("\t"))
    return out


def signature_text(g, d):
    mod = g.decl_module[d]
    src = g.module_source[mod]
    with open(src, encoding="utf-8") as f:
        lines = f.read().split("\n")
    a, b = g.decl_range[d]
    text = "\n".join(lines[a - 1:b])
    # drop the docstring
    text = re.sub(r"/--.*?-/", "", text, flags=re.S)
    cut = text.find(":=")
    return text if cut < 0 else text[:cut]


def label(g, d, replaceable):
    short = d.split(".")[-1]
    if d in replaceable:
        return "replaceable"
    if g.kind[d] in ("def", "abbrev") and (short.endswith("Statement") or short in STATEMENT_DEFS):
        return "scaffold"
    if short.endswith("_of_D4Unique"):
        return "scaffold"
    if g.kind[d] == "theorem" or g.kind[d] == "def":
        sig = signature_text(g, d)
        if re.search(r":\s*[A-Za-z]*Statement\b", sig) or re.search(r"\bD4Unique\b", sig):
            return "scaffold"
    return "essential"


def main(argv):
    g = graph.Graph()
    heads = defaultdict(list)
    for grp, name in read_pairs(argv[1]):
        r = g.resolve(name)
        if len(r) != 1:
            print(f"RESOLVE {grp} {name}: {r}", file=sys.stderr)
        heads[grp].extend(r)
    replaceable = {}
    for row in read_pairs(argv[2]):
        r = g.resolve(row[0])
        if len(r) != 1:
            print(f"RESOLVE replaceable {row[0]}: {r}", file=sys.stderr)
        for d in r:
            replaceable[d] = row[1] if len(row) > 1 else ""
    prmap_mod, prmap_decl = {}, {}
    for row in read_pairs(argv[3]):
        key, pr = row[0], row[1]
        if ":" in key:
            mod, suffix = key.split(":", 1)
            for d in g.resolve(suffix):
                prmap_decl[d] = pr
        else:
            prmap_mod[key] = pr
    allheads = [d for ds in heads.values() for d in ds]
    seen, main_refs = g.closure(allheads)
    for s in IMPLICIT:
        for d in g.resolve(s):
            seen.add(d)
    rows = []
    for d in seen:
        lab = label(g, d, replaceable)
        if any(d.endswith(s) for s in IMPLICIT) and d not in g.closure(allheads)[0]:
            lab = "implicit"
        pr = prmap_decl.get(d) or prmap_mod.get(g.decl_module[d], "?")
        a, b = g.decl_range[d]
        rows.append((pr, g.decl_module[d], d, g.kind[d], lab, b - a + 1))
    # per PR and label
    tab = defaultdict(lambda: defaultdict(lambda: [0, 0]))
    for pr, mod, d, kind, lab, n in rows:
        tab[pr][lab][0] += 1
        tab[pr][lab][1] += n
    print("PR\tessential\tlines\tscaffold\tlines\treplaceable\tlines\timplicit")
    tot = defaultdict(lambda: [0, 0])
    for pr in sorted(tab):
        e, s, r, i = (tab[pr][x] for x in ("essential", "scaffold", "replaceable", "implicit"))
        print(f"{pr}\t{e[0]}\t{e[1]}\t{s[0]}\t{s[1]}\t{r[0]}\t{r[1]}\t{i[0]}")
        for x in ("essential", "scaffold", "replaceable", "implicit"):
            tot[x][0] += tab[pr][x][0]
            tot[x][1] += tab[pr][x][1]
    print("TOTAL\t" + "\t".join(f"{tot[x][0]}\t{tot[x][1]}" for x in
                                 ("essential", "scaffold", "replaceable")) + f"\t{tot['implicit'][0]}")
    notneeded = sorted(set(g.decl_module) - seen, key=lambda d: (g.decl_module[d], g.decl_range[d][0]))
    print(f"NOT IN CLOSURE: {len(notneeded)}")
    for d in notneeded:
        print(f"  {g.decl_module[d]}\t{d}\t{g.kind[d]}\t{g.decl_range[d][0]}-{g.decl_range[d][1]}")
    if len(argv) > 4:
        with open(argv[4], "w", encoding="utf-8") as f:
            for row in sorted(rows):
                f.write("\t".join(str(x) for x in row) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
