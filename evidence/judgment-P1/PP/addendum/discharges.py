"""Traceability of the discharged declarations: for each, the research `_of` name, the final name,
the statement hypotheses with the proved statement that instantiates each, the other binders
(unchanged), and the wrapper whose name the final declaration takes, with the wrapper's own body
when it shows the instantiation.

Standard library only. Run as: python3 -I discharges.py RENAME_MAP_FINAL_TSV OUT_TSV
"""
import re
import sys

sys.path.insert(0, "/tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/PP")
import graph  # noqa: E402

PROVED = {
    "OneStarCutStatement": "wiredCut_oneStar hMGU",
    "MultiCutStatement": "wiredCut_multi hMGU",
    "GenMultiCutStatement": "wiredCut_genMulti hMGU",
    "DecompositionStatement": "fun i l γ => decompF_bijective hMGU i l γ (research: decomposition hMGU)",
    "D4Unique": "(comonoid_classification hMGU A).2.2.2 (research: d4Unique hMGU A)",
    "MIffInMStatement": "mIffInM",
    "HomFamHomBijectionStatement": "homFamHom_bijection",
    "HomFamHomFunctorStatement": "homFamHom_functor",
    "CtxOfListStatement": "ctxOfList_spec",
    "ReusableIsoFamObjStatement": "reusableIsoFamObj hMGU",
    "EveryObjectReusableStatement": "everyObjectReusable hMGU",
    "FamGroundSigmaMatchesStatement": "famGroundSigma_matches",
}


def source_lines(g, d):
    with open(g.module_source[g.decl_module[d]], encoding="utf-8") as f:
        lines = f.read().split("\n")
    a, b = g.decl_range[d]
    return lines, a, b


def header_text(g, d):
    lines, a, b = source_lines(g, d)
    text = "\n".join(lines[a - 1:b])
    text = re.sub(r"/--.*?-/", "", text, flags=re.S)
    return text


def binders(sig):
    """Top-level binder groups `(…)`, `{…}`, `[…]` after the declaration name, up to the type."""
    m = re.search(r"\b(theorem|def|noncomputable def)\s+\S+", sig)
    s = sig[m.end():] if m else sig
    out, depth, cur, opener = [], 0, "", ""
    pairs = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}
    i = 0
    while i < len(s):
        c = s[i]
        if depth == 0:
            if c in pairs:
                depth, opener, cur = 1, c, c
            elif c == ":":
                break
        else:
            cur += c
            if c in pairs:
                depth += 1
            elif c in pairs.values():
                depth -= 1
                if depth == 0:
                    out.append(cur)
                    cur = ""
        i += 1
    return out


def section_vars(g, d):
    """Statement hypotheses given by `variable` lines in force before the declaration."""
    lines, a, b = source_lines(g, d)
    found = []
    for k in range(a - 1):
        s = lines[k]
        if s.startswith("variable") and re.search(r"Statement|D4Unique", s):
            found.append(s.strip())
    return found


def main(argv):
    g = graph.Graph()
    rows = [line.rstrip("\n").split("\t") for line in open(argv[1], encoding="utf-8")][1:]
    wrapper = {}
    for pr, mod, d, f, cat, note, kind in rows:
        if cat == "merged" and note:
            for n in note.split(", "):
                wrapper[n] = d
    out = []
    extra = {"TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00.bt_reach_ctxOfList",
             "TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00.homOfFamHom",
             "TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00.famHomOfHom",
             "TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00.bt_l4T",
             "TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00.bt_reach_all"}
    section = [("(hM : MIffInMStatement)", PROVED["MIffInMStatement"]),
               ("(hBij : HomFamHomBijectionStatement)", PROVED["HomFamHomBijectionStatement"]),
               ("(hFun : HomFamHomFunctorStatement)", PROVED["HomFamHomFunctorStatement"])]
    for pr, mod, d, f, cat, note, kind in rows:
        if cat != "discharged" and d not in extra:
            continue
        sig = header_text(g, d)
        cut = sig.find(":=")
        sig = sig if cut < 0 else sig[:cut]
        bs = binders(sig)
        stmt, other = [], []
        for bnd in bs:
            mt = re.search(r"([A-Za-z]*Statement|D4Unique)\b", bnd)
            if mt and bnd.startswith("(") and mt.group(1) == "D4Unique":
                ma = re.search(r"D4Unique\s+hMGU\s+(.+)\)\s*$", bnd)
                arg = ma.group(1).strip() if ma else "?"
                stmt.append((bnd, f"(comonoid_classification hMGU {arg}).2.2.2 "
                                  f"(research: d4Unique hMGU {arg})"))
            elif mt and bnd.startswith("("):
                stmt.append((bnd, PROVED.get(mt.group(1), "?")))
            else:
                names = re.findall(r"[\(\{\[⦃]\s*([^:\]\}\)]*?)\s*:", bnd)
                other.append((names[0].strip() if names else bnd[:20]))
        if "bt_l4T hM hBij hFun" in sig:  # the section variables of `section Stages`
            stmt = section + stmt
        sv = section_vars(g, d)
        short = d.split(".")[-1]
        w = wrapper.get(short, "")
        wbody = ""
        if w:
            lines, a, b = source_lines(g, w)
            body = " ".join(x.strip() for x in lines[a - 1:b])
            mb = re.search(r":=\s*(.*)$", body)
            wbody = (mb.group(1) if mb else "")[:160]
        out.append((pr, short, f.replace("TranscendentalSyntax.", ""),
                    " ; ".join(f"{s} := {p}" for s, p in stmt) or ("(section) " + " ; ".join(sv)),
                    " ".join(other), w.split(".")[-1] if w else "", wbody))
    with open(argv[2], "w", encoding="utf-8") as fo:
        fo.write("pr\tresearch_of\tfinal\tstatement_hypotheses := proved\tother_binders\twrapper\twrapper_body\n")
        for r in out:
            fo.write("\t".join(r) + "\n")
    print(len(out), "discharged rows")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
