"""Agent Q: validation of qlib against agent M's gnets.py (copied here).

V1. correct_linkings(seq) == the linear G-nets of gnets.gnets(seq, linear_only=True), as sets of
    linkings, on every degree-0 sequent of formulas with <= fmax leaves each and <= smax leaves in
    all, over atoms {0, 1}; and gnets() has no non-linear G-net there (degree 0 => binary cells).
V2. compose(A, B, C, f, g) == agent M's static fusion `fuse` (blocks and classes through the wires),
    for every f in S(A, B), g in S(B, C), over small A, B, C of one degree.
V3. identity laws and associativity on the same families.
"""
import os
import sys
import itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from qlib import (Seq, correct_linkings, dual, nleaves, d, compose, identity, hom, show)
import gnets as M


def m_sequents(atoms, fmax, smax):
    F = M.formulas(fmax, atoms)
    flist = [A for m in F for A in F[m]]
    sz = [M.size(A) for A in flist]
    out = []

    def rec(start, budget, acc):
        if acc:
            out.append([flist[i] for i in acc])
        for i in range(start, len(flist)):
            if sz[i] <= budget:
                rec(i, budget - sz[i], acc + [i])
    rec(0, smax, [])
    return out


def v1(atoms, fmax, smax):
    nseq = nnets = 0
    for fs in m_sequents(atoms, fmax, smax):
        q = Seq(fs)
        if q.defect != 0:
            continue
        nseq += 1
        mine = set(correct_linkings(q))
        ms = M.Sequent(fs)
        theirs = M.gnets(ms)
        lin = set()
        for P, C in theirs:
            assert all(len(b) == 2 for b in P), ('non-binary block at degree 0', fs)
            assert sorted(map(sorted, P)) == sorted(map(sorted, C))
            pr = []
            for b in P:
                a, c = sorted(b)
                pr.append((a, c) if ms.sign[a] == 1 else (c, a))
            lin.add(frozenset(pr))
        assert mine == lin, (fs, mine, lin)
        nnets += len(mine)
    return nseq, nnets


def m_fuse_linear(A, B, C, f, g):
    """Agent M's fuse wants net1 on (B, Gamma) and net2 on (B^perp, Delta), cut formula first.
    f is on [A^perp, B]; reorder its leaves so that B comes first."""
    nA, nB, nC = nleaves(A), nleaves(B), nleaves(C)
    s1 = M.Sequent([B, dual(A)])
    s2 = M.Sequent([dual(B), C])
    # f's leaf j < nA (A^perp) -> nB + j ; f's leaf nA + i (B) -> i
    mv = lambda j: nB + j if j < nA else j - nA
    P1 = [frozenset({mv(a), mv(b)}) for a, b in f]
    P2 = [frozenset({a, b}) for a, b in g]
    P, Cc, vb, cc, cyc = M_fuse(nB, s1, (P1, P1), s2, (P2, P2))
    # composite leaves: s1's non-cut leaves (A^perp, renumbered 0..nA-1), then s2's (C)
    out = set()
    sg = Seq([dual(A), C]).sign
    for b in P:
        assert len(b) == 2
        x, y = sorted(b)
        out.add((x, y) if sg[x] == 1 else (y, x))
    assert sorted(map(sorted, P)) == sorted(map(sorted, Cc))
    return frozenset(out), vb, cc


def M_fuse(nA, s1, net1, s2, net2):
    sys.path.insert(0, HERE)
    import phase2_fuse
    return phase2_fuse.fuse(nA, s1, net1, s2, net2)


def objects(atoms, fmax):
    F = M.formulas(fmax, atoms)
    return [A for m in F for A in F[m]]


def v2_v3(atoms, fmax):
    objs = objects(atoms, fmax)
    bydeg = {}
    for A in objs:
        bydeg.setdefault(d(A), []).append(A)
    ncomp = nassoc = 0
    for dg, obs in bydeg.items():
        for A, B, C in itertools.product(obs, repeat=3):
            hAB, hBC = hom(A, B), hom(B, C)
            if not hAB or not hBC:
                continue
            for f in hAB:
                assert compose(A, A, B, identity(A), f) == f
                assert compose(A, B, B, f, identity(B)) == f
                for g in hBC:
                    h = compose(A, B, C, f, g)
                    assert h in set(hom(A, C)), (show(A), show(B), show(C))
                    hm, vb, cc = m_fuse_linear(A, B, C, f, g)
                    assert vb == 0 and cc == 0
                    assert h == hm, (show(A), show(B), show(C), f, g, h, hm)
                    ncomp += 1
    # associativity on a smaller family
    small = [A for A in objs if nleaves(A) <= 3]
    bydeg = {}
    for A in small:
        bydeg.setdefault(d(A), []).append(A)
    for dg, obs in bydeg.items():
        for A, B, C, D in itertools.product(obs, repeat=4):
            for f in hom(A, B):
                for g in hom(B, C):
                    gf = compose(A, B, C, f, g)
                    for h in hom(C, D):
                        assert compose(A, C, D, gf, h) == compose(A, B, D, f, compose(B, C, D, g, h))
                        nassoc += 1
    return ncomp, nassoc


if __name__ == '__main__':
    print('V1 atoms {0,1}, formulas <= 4 leaves, sequents <= 6 leaves:', v1((0, 1), 4, 6))
    print('V1 atom {0}, formulas <= 6 leaves, sequents <= 8 leaves:', v1((0,), 6, 8))
    print('V2/V3 atoms {0,1}, objects <= 3 leaves (composites, associativity triples):', v2_v3((0, 1), 3))
    print('V2/V3 atom {0}, objects <= 4 leaves:', v2_v3((0,), 4))
