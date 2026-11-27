"""eta-configurations and the unit law; and two hand claims.
(a) eta_A on (A^perp, A) is accepted by the tree pole for both families (all A up to NMAX leaves);
(b) P o eta_A = P (transported) for every partition P on (A, Gamma), Gamma up to 2 leaves;
(c) W(C) is tree-orthogonal to W(C^perp) for every C up to NMAX leaves (the induction behind (a));
(d) unicyclic + (S1)+(S2): |- X*X^, Y*Y^ has no accepted configuration, while |- X*X^ has one.
"""
import sys
sys.path.insert(0, sys.argv[1])
from regcore import *

NMAX = int(sys.argv[2])


def fuse(P1, P2, nA, n1, n2):
    cells = [('a', b) for b in P1] + [('b', b) for b in P2]
    idx1, idx2, off2 = block_of(P1), block_of(P2), len(P1)
    parent = list(range(len(cells)))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for l in range(nA):
        u, v = find(idx1[l]), find(off2 + idx2[l])
        if u != v:
            parent[u] = v
    groups = {}
    for k, (side, b) in enumerate(cells):
        g = groups.setdefault(find(k), set())
        for x in b:
            if x >= nA:
                g.add(x - nA if side == 'a' else (n1 - nA) + (x - nA))
    return frozenset(frozenset(g) for g in groups.values() if g)


bad_a = bad_b = bad_c = 0
for nA in range(1, NMAX + 1):
    for A in shapes_canon(nA):
        Ad = dual_shape(A)
        # (a) eta on (A^perp, A): leaves 0..nA-1 of A^perp, nA..2nA-1 of A; cells {i, nA+i}
        eta = tuple(frozenset([i, nA + i]) for i in range(nA))
        for fam in ('sw', 'wit'):
            if not accepted(profile(eta, seq_tests((Ad, A), fam), 2 * nA), 'tree'):
                bad_a += 1
        # (c) W(A) against W(A^perp) on the same leaves
        WA = seq_tests((Ad,), 'wit')   # W((A^perp)^perp) = W(A), as partitions of A's leaves
        WAd = seq_tests((A,), 'wit')   # W(A^perp)
        for R in WA:
            for S in WAd:
                if graph_stats(R, S, nA) != (1, 0):
                    bad_c += 1
        # (b) unit law: P on (A, Gamma), eta on (A^perp, A'): P o eta = P
        for G in [()] + [g for k in (1, 2) for g in sequents(k)]:
            n1 = nA + seq_n(G)
            for P in set_partitions(n1):
                # eta2 on (A^perp, A'): leaves 0..nA-1 = A^perp, nA..2nA-1 = A'
                Pc = fuse(P, eta, nA, n1, 2 * nA)
                # expected: Gamma-leaves x>=nA -> x-nA; A-leaves i -> (n1-nA) + i
                exp = frozenset(frozenset((x - nA) if x >= nA else (n1 - nA) + x for x in b) for b in P)
                if Pc != exp:
                    bad_b += 1
print("(a) eta rejected by the tree pole:", bad_a)
print("(b) unit-law failures:", bad_b)
print("(c) W(C) x W(C^perp) pairs that are not trees:", bad_c)

# (d)
seq1 = (('T', 'L', 'L'),)
seq2 = (('T', 'L', 'L'), ('T', 'L', 'L'))
lab2 = [('X', 0), ('X', 1), ('Y', 0), ('Y', 1)]


def s2(P, lab):
    return all(len(b) >= 2 for b in P) and all(
        len(b) != 2 or (lab[min(b)][0] == lab[max(b)][0] and lab[min(b)][1] != lab[max(b)][1]) for b in P)


acc1 = [P for P in set_partitions(2) if s2(P, lab2[:2]) and accepted(profile(P, seq_tests(seq1, 'sw'), 2), 'unicyc')]
acc2 = [P for P in set_partitions(4) if s2(P, lab2) and accepted(profile(P, seq_tests(seq2, 'sw'), 4), 'unicyc')]
print("(d) |- X*X^ unicyclic (S1)+(S2):", [[sorted(b) for b in P] for P in acc1],
      "; |- X*X^, Y*Y^:", [[sorted(b) for b in P] for P in acc2])
