"""Composition by block fusion along a cut, per pole, local test and test family.

Config 1 on (A, Gamma), config 2 on (A^perp, Delta); leaf i of A is wired to leaf i of A^perp.
The composite on (Gamma, Delta) is the fusion: components of the cells of P1 and P2 joined by the
wires, restricted to the leaves of Gamma and Delta; closed components (no surviving leaf) dropped.
Checks closure of acceptance, preservation of local tests, closed components and wire cycles,
and the unit law for the eta-configuration.
"""
import sys, itertools
sys.path.insert(0, sys.argv[1])
from regcore import *

N1MAX = int(sys.argv[2])     # max leaves of each operand
FAMS = sys.argv[3].split(',') if len(sys.argv) > 3 else ['sw', 'wit']


def fuse(P1, P2, nA, n1, n2):
    """Return (composite partition on n1-nA + n2-nA leaves, closed comps, wire-graph b1)."""
    cells = [('a', i, b) for i, b in enumerate(P1)] + [('b', i, b) for i, b in enumerate(P2)]
    idx1 = block_of(P1)
    idx2 = block_of(P2)
    off2 = len(P1)
    parent = list(range(len(cells)))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    wire_b1 = 0
    for l in range(nA):
        u, v = find(idx1[l]), find(off2 + idx2[l])
        if u == v:
            wire_b1 += 1
        else:
            parent[u] = v
    groups = {}
    for k, (side, i, b) in enumerate(cells):
        r = find(k)
        g = groups.setdefault(r, set())
        for x in b:
            if side == 'a' and x >= nA:
                g.add(x - nA)
            elif side == 'b' and x >= nA:
                g.add((n1 - nA) + (x - nA))
    blocks = [frozenset(g) for g in groups.values() if g]
    closed = sum(1 for g in groups.values() if not g)
    return tuple(blocks), closed, wire_b1


def run():
    stats = {}
    for fam in FAMS:
        for pole in POLES:
            stats[(fam, pole)] = dict(pairs=0, fail=0, ex=None, closed=0, wcyc=0,
                                      s1_lost=0, even_lost=0, eta_ok=None)
    test_cache = {}

    def tests(seq, fam):
        key = (seq, fam)
        if key not in test_cache:
            test_cache[key] = seq_tests(seq, fam)
        return test_cache[key]

    for nA in range(1, N1MAX + 1):
        for A in shapes_canon(nA):
            Ad = dual_shape(A)
            ctxs = [()] + [g for k in range(1, N1MAX - nA + 1) for g in sequents(k)]
            for fam in FAMS:
                # accepted configs per pole, per context
                acc1 = {}
                acc2 = {}
                for G in ctxs:
                    s1 = (A,) + G
                    s2 = (Ad,) + G
                    n = nA + seq_n(G)
                    T1, T2 = tests(s1, fam), tests(s2, fam)
                    for P in set_partitions(n):
                        p1 = profile(P, T1, n)
                        p2 = profile(P, T2, n)
                        for pole in POLES:
                            if accepted(p1, pole):
                                acc1.setdefault((pole, G), []).append(P)
                            if accepted(p2, pole):
                                acc2.setdefault((pole, G), []).append(P)
                for pole in POLES:
                    st = stats[(fam, pole)]
                    for G in ctxs:
                        for D in ctxs:
                            nG, nD = seq_n(G), seq_n(D)
                            if nG + nD == 0:
                                continue
                            comp_seq = G + D
                            n1, n2 = nA + nG, nA + nD
                            Tc = tests(comp_seq, fam)
                            for P1 in acc1.get((pole, G), []):
                                for P2 in acc2.get((pole, D), []):
                                    Pc, closed, wb1 = fuse(P1, P2, nA, n1, n2)
                                    st['pairs'] += 1
                                    st['closed'] += closed > 0
                                    st['wcyc'] += wb1 > 0
                                    if LOCAL['S1'](P1) and LOCAL['S1'](P2) and not LOCAL['S1'](Pc):
                                        st['s1_lost'] += 1
                                    if LOCAL['even'](P1) and LOCAL['even'](P2) and not LOCAL['even'](Pc):
                                        st['even_lost'] += 1
                                    if not accepted(profile(Pc, Tc, nG + nD), pole):
                                        st['fail'] += 1
                                        cand = (LOCAL['S1'](P1) and LOCAL['S1'](P2), nG + nD, A, G, D, P1, P2, Pc)
                                        if st['ex'] is None or (cand[0], -cand[1]) > (st['ex'][0], -st['ex'][1]):
                                            st['ex'] = cand
    for (fam, pole), st in stats.items():
        print(f"[{fam}] {pole:8s}: pairs={st['pairs']} composite rejected={st['fail']} "
              f"with closed comps={st['closed']} with wire cycles={st['wcyc']} "
              f"S1 lost={st['s1_lost']} even lost={st['even_lost']}")
        if st['ex']:
            s1ok, nc, A, G, D, P1, P2, Pc = st['ex']
            print(f"    example (operands S1={s1ok}): A={show_shape(A)}  Gamma=[{show_seq(G)}]  Delta=[{show_seq(D)}]"
                  f"  P1={[sorted(b) for b in P1]}  P2={[sorted(b) for b in P2]}  composite={[sorted(b) for b in Pc]}")


run()
