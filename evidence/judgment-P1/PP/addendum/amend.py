"""Apply the addendum's amendments to the rename map: rename-map-final.tsv -> rename-map-v2.tsv,
then check the new map: final names distinct, no full-name clash with main, per-PR counts.

Standard library only. Run as:
  python3 -I amend.py RENAME_MAP_FINAL_TSV API_REAUDIT_TSV DECLS_TSV MAIN_LAST_TSV NOTINCLOSURE_TSV OUT_TSV
"""
import collections
import re
import sys

LS = "TranscendentalSyntax.MLL.LocalisedStellar."
SHORT = {"L1.": "TranscendentalSyntax.MLL.ProbeR00.",
         "L2.": "TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00.",
         "L3.": "TranscendentalSyntax.MLL.R00Obstructions.",
         "L4.": "TranscendentalSyntax.MLL.ProbeFamM."}
# the identification moves from E12 to E7 (module TermCategoryLists)
IDENT = {"ctxOfList", "listOfCtx", "bb_ctx_ext", "ctxOfList_spec", "homOfFamHom", "famHomOfHom",
         "mIffInM", "homFamHom_bijection", "homFamHom_functor"}
PORTED = {"essential", "discharged", "kept (re-audit)"}


def full(short):
    for k, v in SHORT.items():
        if short.startswith(k):
            return v + short[len(k):]
    return "TranscendentalSyntax." + short


def main(argv):
    rows = [line.rstrip("\n").split("\t") for line in open(argv[1], encoding="utf-8")]
    head, rows = rows[0], rows[1:]
    decl_mod = {}
    for line in open(argv[3], encoding="utf-8"):
        tree, mod, name, a, b, kind = line.rstrip("\n").split("\t")
        decl_mod[name] = (mod, kind)
    main_full = {}
    for line in open(argv[4], encoding="utf-8"):
        last, mod, name = line.rstrip("\n").split("\t")[:3]
        main_full[name] = mod
    by_name = {r[2]: r for r in rows}
    for r in rows:
        pr, mod, d, f, cat, note, kind = r
        short = d.split(".")[-1]
        if pr == "G5":
            r[0] = "E0"
            r[3] = f.replace("TranscendentalSyntax.", LS, 1)
        if short in IDENT and pr == "E12":
            r[0] = "E7"
            if short == "bb_ctx_ext":
                r[3] = LS + "TermCategoryLists.ctx_ext"
        if short == "bb_oneVar_iff_isUnary":
            r[3], r[4], r[5] = "-", "dropped", "rfl once IsUnary abbreviates TermCategory.OneVar"
        if short == "bt_reach_ctxOfList":
            r[4] = "discharged"
            r[5] = "hM hBij hFun (section variables) := mIffInM, homFamHom_bijection, homFamHom_functor"
        if d.endswith("FreeTermLifts.subst_of_ground"):
            r[3] = "TranscendentalSyntax.SourceStellar.Term.subst_of_ground"
        if d.endswith("ProbeR00.Term.subst_of_ground"):
            r[5] = "SourceStellar.Term.subst_of_ground (G2)"
        if short in ("InM", "IsUnary", "substX") and pr == "E7":
            r[5] = ("abbreviation of TermCategory." +
                    {"InM": "M", "IsUnary": "OneVar", "substX": "inst (arguments exchanged)"}[short])
    for r in rows:  # the package's numeric PR labels, in the G/E labels
        r[5] = re.sub(r"PR 1\b", "G1", r[5].replace("PR 11", "E7").replace("PR 12", "E8")
                      .replace("PR 5", "E1").replace("PR01", "G1").replace("PR02", "G2"))
        r[5] = r[5].replace("SourceStellar.FreeTermLifts.subst_of_ground (main, G2, stated with Term.Ground)",
                            "SourceStellar.Term.subst_of_ground (G2, stated with Term.Ground)")
        if short in ("CtxOfListStatement", "HomFamHomBijectionStatement", "HomFamHomFunctorStatement",
                     "MIffInMStatement") and pr == "E12":
            r[0] = "E7"  # inlined into the identification, which moves to E7
    finals = {r[3] for r in rows if r[3] != "-"}
    notin = {}
    for line in open(argv[5], encoding="utf-8"):
        p = line.rstrip("\n").split("\t")
        if len(p) >= 3:
            notin[p[1]] = (p[0], p[2])
    macro = [n for n in decl_mod if "macroRules" in n and "termCut" in n]
    added, skipped, accounted = [], [], []
    for line in open(argv[2], encoding="utf-8"):
        if line.startswith("#") or not line.strip():
            continue
        s, name, cls, pr, final, reason = line.rstrip("\n").split("\t")
        if s not in ("outside", "copy"):
            continue
        dependency = s == "outside" and cls == "b" and pr != "-" and not final.startswith("(")
        d = full(name)
        if name.startswith("(macro") and macro:
            d = macro[0]
        if cls != "a" and not dependency:
            if s == "outside":  # not ported: record it, so that every research declaration is accounted for
                mod, kind = decl_mod.get(d, notin.get(name, ("?", "?")))
                cat = "inlined" if final.startswith("(inlined") else "unpromoted"
                accounted.append([pr, mod, d, "-", cat, reason, kind])
            continue
        if d in by_name and by_name[d][4] in PORTED:
            continue
        if d in by_name:  # a copy now kept
            r = by_name[d]
            r[0], r[4], r[5] = pr, "kept (re-audit)", reason
            r[3] = final if final.startswith("TranscendentalSyntax.") else ("TranscendentalSyntax." + final)
            continue
        fname = final
        if not fname.startswith("TranscendentalSyntax."):
            fname = ("TranscendentalSyntax.MLL." + fname) if fname.startswith("TermCategory.") else (LS + fname)
        if fname in finals:  # the name is already carried by a ported (discharged) declaration
            skipped.append((name, fname))
            mod, kind = decl_mod.get(d, ("?", "?"))
            accounted.append([pr, mod, d, "-", "merged",
                              "carried by " + fname.replace("TranscendentalSyntax.", "") + ": " + reason, kind])
            continue
        mod, kind = decl_mod.get(d, ("?", "?"))
        if mod == "?":
            print("not found in decls:", d)
        added.append([pr, mod, d, fname, "kept (re-audit)" if cls == "a" else "kept (dependency)",
                      reason, kind])
    added.append(["E12", "(new)", "(new)", LS + "famF_isEquivalence", "new",
                  "K3 as one equivalence theorem, against TermCategory (review 33, amendment 6)", "theorem"])
    added.append(["G2", "(new)", "(new)", "TranscendentalSyntax.SourceStellar.Term.ground_iff_forall_not_hasVar",
                  "new", "FreeTermLifts.Ground's form of Term.Ground (planned in the package)", "theorem"])
    added.append(["E0", "(new)", "(new)", LS + "CategoryData.categoryLaws", "new",
                  "the link lemma: every CategoryData is a case of CategoryLaws (decision of 7237456343)", "theorem"])
    allrows = rows + added + accounted
    research = [r[2] for r in allrows if r[2] != "(new)"]
    missing = [n for n in decl_mod if n not in set(research)]
    extra = [n for n in research if n not in decl_mod]
    print("research declarations", len(decl_mod), "rows", len(research), "distinct", len(set(research)),
          "missing", missing[:5], "extra", extra[:5])
    with open(argv[6], "w", encoding="utf-8") as fo:
        fo.write("\t".join(head) + "\n")
        for r in allrows:
            fo.write("\t".join(r) + "\n")
    print(len(added), "rows added;", len(skipped), "re-audit rows already carried:",
          ", ".join(n for n, _ in skipped))
    # checks
    cnt = collections.Counter(r[3] for r in allrows if r[3] != "-" and r[4] in PORTED | {"kept (dependency)", "new"})
    dup = [n for n, c in cnt.items() if c > 1]
    print("duplicate final names:", dup or "none")
    clash = [n for n in cnt if n in main_full]
    print("full-name clashes with main:", clash or "none")
    lastmain = collections.defaultdict(list)
    for n in main_full:
        lastmain[n.split(".")[-1]].append(n)
    for r in added:
        last = r[3].split(".")[-1]
        if last in lastmain:
            print("same last component as main:", r[3], "~", ", ".join(lastmain[last][:3]))
    per = collections.Counter()
    new = collections.Counter()
    for r in allrows:
        if r[4] in PORTED or r[4] == "kept (dependency)":
            per[r[0]] += 1
        elif r[4] == "new":
            new[r[0]] += 1
    order = ["G1", "G2", "G3", "G4", "E0"] + [f"E{k}" for k in range(1, 15)]
    print("ported per PR:", " ".join(f"{p} {per[p]}" + (f"(+{new[p]} new)" if new[p] else "") for p in order if per[p] or new[p]))
    print("total ported", sum(per.values()), "new", sum(new.values()))
    cats = collections.Counter(r[4] for r in allrows)
    print("categories:", dict(cats))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
