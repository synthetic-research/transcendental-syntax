"""Compare a research run of GateHashes.lean with a ported run (the cumulative gate, steps 5-7).

Standard library only. Run as:
  python3 -I gate_compare.py RESEARCH_TSV RESEARCH_REPORT_TSV PORTED_TSV PORTED_REPORT_TSV [DECLARED_TSV]

Each run line is: final name, kind, type hash, binder signature, value hash, module.
DECLARED_TSV lists the declared changes: final name, field (type, value, binders, kind), reason.
For every research row it reports:
  TYPE      the type hashes differ (after R1-R4 on the research side)
  BINDERS   the binder infos of the top-level binders differ (Expr.hash ignores them)
  NAMES     only the names of top-level binders differ (a note, not a failure)
  VALUE     the value hashes differ (definitions, inductive types, structures)
  KIND      the kinds differ (def, abbrev, theorem, structure, inductive)
  MISSING   the final name is not in the ported build
A difference listed in DECLARED_TSV is reported as DECLARED instead. The research report's FAIL
lines (R3 MISMATCH, R3-UNLISTED, R1R2-LEFT, RESEARCH-MISSING) and the ported report's are failures;
UNMAPPED lines are warnings. The exit status is 1 when anything fails.
"""
import collections
import sys


def load(path):
    rows = {}
    for line in open(path, encoding="utf-8"):
        p = line.rstrip("\n").split("\t")
        if len(p) >= 6:
            rows[p[0]] = {"kind": p[1], "type": p[2], "binders": p[3], "value": p[4], "module": p[5]}
    return rows


def infos(sig):
    return [b[0] for b in sig.split(" ") if b]


def names(sig):
    return [b[1:-1] for b in sig.split(" ") if b]


def main(argv):
    research, rrep, ported, prep = argv[1:5]
    declared = collections.defaultdict(dict)
    if len(argv) > 5:
        for line in open(argv[5], encoding="utf-8"):
            if line.startswith("#") or not line.strip():
                continue
            p = line.rstrip("\n").split("\t")
            declared[p[0]][p[1]] = p[2] if len(p) > 2 else ""
    r, q = load(research), load(ported)
    counts = collections.Counter()
    out = []
    for name, a in r.items():
        b = q.get(name)
        if b is None:
            kind = "DECLARED" if "missing" in declared[name] else "MISSING"
            out.append((kind, name, "not in the ported build"))
            counts[kind] += 1
            continue
        problems = []
        if a["type"] != b["type"]:
            problems.append(("type", "TYPE", f"{a['type']} vs {b['type']}"))
        if infos(a["binders"]) != infos(b["binders"]):
            problems.append(("binders", "BINDERS", f"{a['binders']} | {b['binders']}"))
        elif names(a["binders"]) != names(b["binders"]):
            problems.append(("names", "NAMES", f"{a['binders']} | {b['binders']}"))
        if a["value"] != b["value"]:
            problems.append(("value", "VALUE", f"{a['value']} vs {b['value']}"))
        if a["kind"] != b["kind"]:
            problems.append(("kind", "KIND", f"{a['kind']} vs {b['kind']}"))
        if not problems:
            counts["OK"] += 1
            continue
        for field, kind, detail in problems:
            if field in declared[name]:
                kind = "DECLARED"
                detail += " (" + declared[name][field] + ")"
            out.append((kind, name, detail))
            counts[kind] += 1
    for path, side in ((rrep, "research"), (prep, "ported")):
        for line in open(path, encoding="utf-8"):
            p = line.rstrip("\n").split("\t")
            if len(p) >= 3 and p[2] in ("FAIL", "MISMATCH"):
                out.append((p[1], p[0], side + ": " + (p[3] if len(p) > 3 else "")))
                counts[p[1]] += 1
            elif len(p) >= 3 and p[2] == "WARN":
                counts["UNMAPPED (warning)"] += 1
            elif len(p) >= 3 and p[1] == "R3" and p[2] == "OK":
                counts["R3 OK"] += 1
    extra = sorted(set(q) - set(r))
    for name in extra:
        out.append(("EXTRA", name, "in the ported run, not in the research run"))
        counts["EXTRA"] += 1
    for kind, name, detail in sorted(out):
        print(f"{kind}\t{name}\t{detail}")
    print("summary:", ", ".join(f"{k} {v}" for k, v in sorted(counts.items())))
    bad = {k for k in counts if k not in ("OK", "DECLARED", "NAMES", "R3 OK", "UNMAPPED (warning)")}
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
