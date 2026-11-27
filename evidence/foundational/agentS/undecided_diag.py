"""Diagnose the undecided (bound-hit) verdicts of the family checks: for each (Phi, v, test) with
verdict None, report the classes found and whether a found class contains a cycle (edges >= vertices),
which by not_finiteClasses_of_onCycle gives infinitely many classes (failure under both poles).
Agent S, #58 D2. Evidence only. Usage: python3 -I undecided_diag.py typed|untyped case ..."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from famlib import *
from single_atom import EXTRA as EX2
from fam_propF import EXTRA as EX1

def diag(G, phi, v, typed, succ, extra=7):
    Gv = [inst(f, v) for f in G]
    out = []
    for blocks, root in seq_structs(Gv):
        for pl in payloads(Gv, typed):
            T = build_test(Gv, blocks, root, pl)
            K = Const(phi + relocate(T))
            bound = 2 * len(phi) + len(T) + extra
            if succ(K, bound) is None:
                found, hit = classes(K, bound)
                cyc = []
                for c, (labels, adj, s) in found.items():
                    e = len(adj) // 2
                    cyc.append(e >= len(labels))
                out.append((len(found), cyc))
    return out

typed = sys.argv[1] == 'typed'
for case in sys.argv[2:]:
    G = CASES.get(case) or EX1.get(case) or EX2[case]
    tot = cyclic = other = 0
    for phi in designs(G):
        if not in_des(G, phi, typed, succ_once):
            continue
        for v in all_v(G):
            if pass_v(G, phi, v, typed, succ_once) is False:
                continue
            if pass_v(G, phi, v, typed, succ_once, extra=7) is not None:
                continue
            for n, cyc in diag(G, phi, v, typed, succ_once):
                tot += 1
                if any(cyc):
                    cyclic += 1
                else:
                    other += 1
                    print('   NON-CYCLIC undecided:', case, vname(v), fmt(phi), n, cyc)
    print('%-8s %s: undecided unions=%d, with a cyclic found class=%d, other=%d' % (case, 'typed' if typed else 'untyped', tot, cyclic, other))
