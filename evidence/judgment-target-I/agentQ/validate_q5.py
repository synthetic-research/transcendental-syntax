"""Agent Q: V2 on two atoms, objects <= 3 leaves, all triples within one (degree, balance) group
(a degree-0 arrow A -> B needs d(A) = d(B) and equal atom balances).  v2() is copied from
validate_q3.py (which runs its checks at import)."""
import os, sys, time, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from qlib import hom, compose, identity, d, lits
from validate_q import m_fuse_linear, objects
def v2(objs, triples=None):
    n = 0
    bydeg = {}
    for A in objs: bydeg.setdefault(d(A), []).append(A)
    it = triples if triples is not None else (t for obs in bydeg.values() for t in itertools.product(obs, repeat=3))
    for A, B, C in it:
        if d(A) != d(B) or d(B) != d(C): continue
        hAB, hBC = hom(A, B), hom(B, C)
        if not hAB or not hBC: continue
        hAC = set(hom(A, C))
        for f in hAB:
            assert compose(A, A, B, identity(A), f) == f
            assert compose(A, B, B, f, identity(B)) == f
            for g in hBC:
                h = compose(A, B, C, f, g)
                assert h in hAC
                hm, vb, cc = m_fuse_linear(A, B, C, f, g)
                assert vb == 0 and cc == 0 and h == hm
                n += 1
    return n

t0 = time.time()
objs = objects((0, 1), 3)
groups = {}
for A in objs:
    bal = [0, 0]
    for i, s in lits(A): bal[i] += s
    groups.setdefault((d(A), tuple(bal)), []).append(A)
n = 0
for key, obs in groups.items():
    n += v2(obs)
print('V2 two atoms, objects <= 3 leaves, all triples within (degree, balance) groups: composites', n, '%.0fs' % (time.time() - t0), flush=True)
