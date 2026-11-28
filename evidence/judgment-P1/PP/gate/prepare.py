"""Prepare the inputs of GateHashes.lean from the promotion package's tables.

Standard library only. Run as:
  python3 -I prepare.py RENAME_MAP_V2_TSV DISCHARGES_TSV DECLS_TSV MAIN_LAST_TSV R4_RULES_TSV OUT_DIR

Writes into OUT_DIR:
  rows.tsv        pr, tree, research name, final name, category, kind: the ported rows
  renames.tsv     research name -> final name: ported rows, resolved copies, then the R4 rules
  inlined.txt     the statement propositions that R1 unfolds
  hyps.txt        the statement propositions whose binders R3 removes (and R2 for MIffInMStatement)
  discharged.tsv  research name, final name, the binder names R3 must remove (in order)
  fallbacks.tsv   research module, research namespace, final namespace: for names the map does not
                  list (auto-generated instances, private helpers), reported as UNMAPPED when used
  modules-<tree>.txt  the research modules of each build, to import
"""
import collections
import os
import re
import sys

PORTED = {"essential", "discharged", "kept (re-audit)", "kept (dependency)"}
TS = "TranscendentalSyntax."


def resolve(token, finals_by_last, main_names, final_names):
    """The full name of a copy's replacement, from the first word of its note."""
    if not re.match(r"^[A-Za-z_][A-Za-z0-9_.']*$", token) or token in ("Iff.rfl",):
        return None
    cands = []
    if token.startswith("LocalisedStellar.") or token.startswith("TermCategory."):
        cands.append(TS + "MLL." + token)
    cands.append(TS + token)
    cands.append(TS + "MLL.LocalisedStellar." + token)
    for c in cands:
        if c in main_names or c in final_names:
            return c
    hits = finals_by_last.get(token, [])
    if len(hits) == 1:
        return hits[0]
    return None


def main(argv):
    mp, dis, decls, mainlast, r4, out = argv[1:7]
    os.makedirs(out, exist_ok=True)
    tree = {}
    mods = collections.defaultdict(set)
    for line in open(decls, encoding="utf-8"):
        t, mod, name, a, b, kind = line.rstrip("\n").split("\t")
        tree[name] = t
        mods[t].add(mod)
    main_names = set()
    for line in open(mainlast, encoding="utf-8"):
        p = line.rstrip("\n").split("\t")
        if len(p) >= 3:
            main_names.add(p[2])
    rows = [l.rstrip("\n").split("\t") for l in open(mp, encoding="utf-8")][1:]
    final_names = {r[3] for r in rows if r[3] != "-"}
    finals_by_last = collections.defaultdict(list)
    for f in final_names:
        finals_by_last[f.split(".")[-1]].append(f)
    renames, unresolved = [], []
    with open(os.path.join(out, "rows.tsv"), "w", encoding="utf-8") as fo:
        for pr, mod, d, f, cat, note, kind in rows:
            if cat in PORTED:
                fo.write("\t".join([pr, tree.get(d, "?"), d, f, cat, kind]) + "\n")
                if d != f:
                    renames.append((d, f))
    for pr, mod, d, f, cat, note, kind in rows:
        if cat == "replaceable":
            token = note.split(" ")[0].rstrip(",")
            r = resolve(token, finals_by_last, main_names, final_names)
            if r:
                renames.append((d, r))
            else:
                unresolved.append((d, note))
    inlined = [d for pr, mod, d, f, cat, note, kind in rows if cat == "inlined"]
    short_inl = {d.split(".")[-1]: d for d in inlined}
    with open(os.path.join(out, "inlined.txt"), "w", encoding="utf-8") as fo:
        fo.write("\n".join(inlined) + "\n")
    # the discharges: binder names and the statement propositions they are typed by
    by_final = {r[3]: r[2] for r in rows if r[3] != "-"}
    hyps = set()
    with open(os.path.join(out, "discharged.tsv"), "w", encoding="utf-8") as fo:
        for line in list(open(dis, encoding="utf-8"))[1:]:
            pr, of, final, hyp, other, w, wb = line.rstrip("\n").split("\t")
            ffull = TS + final
            d = by_final.get(ffull)
            if d is None:
                print("discharged row without a map row:", final)
                continue
            names = []
            for part in hyp.split(" ; "):
                m = re.match(r"\((\S+) : ([^\s)]+)", part)
                if m:
                    names.append(m.group(1))
                    hyps.add(short_inl.get(m.group(2), m.group(2)))
            fo.write("\t".join([d, ffull, ",".join(names)]) + "\n")
    with open(os.path.join(out, "hyps.txt"), "w", encoding="utf-8") as fo:
        fo.write("\n".join(sorted(hyps)) + "\n")
    # namespace fallbacks per research module: the most common (research ns, final ns) pair
    pairs = collections.defaultdict(collections.Counter)
    for pr, mod, d, f, cat, note, kind in rows:
        if cat in PORTED and d.split(".")[-1] == f.split(".")[-1]:
            rn, fn = d.rsplit(".", 1)[0], f.rsplit(".", 1)[0]
            if not rn.startswith("_private"):
                pairs[mod][(rn, fn)] += 1
    with open(os.path.join(out, "fallbacks.tsv"), "w", encoding="utf-8") as fo:
        for mod, c in sorted(pairs.items()):
            seen = set()
            for (rn, fn), k in c.most_common():
                if rn in seen:
                    continue
                seen.add(rn)
                fo.write("\t".join([mod, rn, fn, str(k)]) + "\n")
    for line in open(r4, encoding="utf-8"):
        if line.startswith("#") or not line.strip():
            continue
        a, b = line.rstrip("\n").split("\t")[:2]
        renames.append((a, b))
    with open(os.path.join(out, "renames.tsv"), "w", encoding="utf-8") as fo:
        for a, b in renames:
            fo.write(a + "\t" + b + "\n")
    for t, ms in mods.items():
        with open(os.path.join(out, f"modules-{t}.txt"), "w", encoding="utf-8") as fo:
            fo.write("\n".join(sorted(ms)) + "\n")
    print(len(rows), "map rows;", sum(1 for r in rows if r[4] in PORTED), "ported;", len(renames), "renames;",
          len(inlined), "inlined;", len(hyps), "hypothesis propositions")
    print("copies without a resolved replacement (theorems or Iff.rfl, not used in types):")
    for d, note in unresolved:
        print("  ", d.replace(TS, ""), "|", note)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
