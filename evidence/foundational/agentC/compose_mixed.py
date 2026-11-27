"""Mixed-pole composition: config 1 accepted by pole S1 on (A, Gamma), config 2 by pole S2 on
(A^perp, Delta); is the composite accepted by S3?  Looks for module structures (cyclic poles acted on
by the acyclic polycategory).  Evidence only."""
import sys
sys.path.insert(0, sys.argv[1])
from regcore import *

N1MAX = int(sys.argv[2])
FAM = sys.argv[3] if len(sys.argv) > 3 else 'sw'
TRIPLES = [('unicyc', 'tree', 'unicyc'), ('tree', 'unicyc', 'unicyc'), ('rank1', 'tree', 'rank1'),
           ('rank1', 'forest', 'rank1'), ('unicyc', 'forest', 'rank1'), ('rank<=1', 'tree', 'rank<=1'),
           ('rank<=1', 'forest', 'rank<=1'), ('unicyc', 'unicyc', 'rank<=1')]


def fuse(P1, P2, nA, n1, n2):
    cells = [('a', b) for b in P1] + [('b', b) for b in P2]
    idx1, idx2, off2 = block_of(P1), block_of(P2), len(P1)
    parent = list(range(len(cells)))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    wb1 = 0
    for l in range(nA):
        u, v = find(idx1[l]), find(off2 + idx2[l])
        if u == v:
            wb1 += 1
        else:
            parent[u] = v
    groups = {}
    for k, (side, b) in enumerate(cells):
        g = groups.setdefault(find(k), set())
        for x in b:
            if x >= nA:
                g.add(x - nA if side == 'a' else (n1 - nA) + (x - nA))
    return tuple(frozenset(g) for g in groups.values() if g), wb1


cache = {}


def tests(seq):
    if seq not in cache:
        cache[seq] = seq_tests(seq, FAM)
    return cache[seq]


res = {t: [0, 0, None] for t in TRIPLES}
for nA in range(1, N1MAX + 1):
    for A in shapes_canon(nA):
        Ad = dual_shape(A)
        ctxs = [()] + [g for k in range(1, N1MAX - nA + 1) for g in sequents(k)]
        acc1, acc2 = {}, {}
        for G in ctxs:
            n = nA + seq_n(G)
            for P in set_partitions(n):
                p1 = profile(P, tests((A,) + G), n)
                p2 = profile(P, tests((Ad,) + G), n)
                for pole in POLES:
                    if accepted(p1, pole):
                        acc1.setdefault((pole, G), []).append(P)
                    if accepted(p2, pole):
                        acc2.setdefault((pole, G), []).append(P)
        for (s1, s2, s3) in TRIPLES:
            for G in ctxs:
                for D in ctxs:
                    nG, nD = seq_n(G), seq_n(D)
                    if nG + nD == 0:
                        continue
                    Tc = tests(G + D)
                    for P1 in acc1.get((s1, G), []):
                        for P2 in acc2.get((s2, D), []):
                            Pc, wb1 = fuse(P1, P2, nA, nA + nG, nA + nD)
                            r = res[(s1, s2, s3)]
                            r[0] += 1
                            if not accepted(profile(Pc, Tc, nG + nD), s3):
                                r[1] += 1
                                if r[2] is None:
                                    r[2] = (show_shape(A), show_seq(G), show_seq(D), [sorted(b) for b in P1],
                                            [sorted(b) for b in P2], [sorted(b) for b in Pc],
                                            sorted(profile(Pc, Tc, nG + nD)))
for t, (pairs, fails, ex) in res.items():
    print(f"[{FAM}] {t[0]} o {t[1]} -> {t[2]}: pairs={pairs} composite rejected={fails}")
    if ex:
        print("     e.g.", ex)
