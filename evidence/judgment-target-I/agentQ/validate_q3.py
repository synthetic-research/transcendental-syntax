"""Agent Q: V2/V3 of validate_q.py on a feasible scope (the earlier scope, objects <= 3 leaves over
two atoms, is millions of triples).  V2: compose == agent M's static fusion, and the composite is a
correct linking, no vanished block and no closed class (no loop); identity laws.  V3: associativity.
Scope: one atom, objects <= 3 leaves (all triples / quadruples of one degree); two atoms, objects <= 2
leaves; plus a seeded random sample of 3-leaf two-atom triples."""
import os, sys, time, random, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from qlib import hom, compose, identity, d, nleaves, show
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

def v3(objs):
    n = 0
    bydeg = {}
    for A in objs: bydeg.setdefault(d(A), []).append(A)
    for obs in bydeg.values():
        for A, B, C, D in itertools.product(obs, repeat=4):
            for f in hom(A, B):
                for g in hom(B, C):
                    gf = compose(A, B, C, f, g)
                    for h in hom(C, D):
                        assert compose(A, C, D, gf, h) == compose(A, B, D, f, compose(B, C, D, g, h))
                        n += 1
    return n

t0 = time.time()
o1 = objects((0,), 3)
print('V2 one atom, objects <= 3 leaves: composites checked', v2(o1), '%.0fs' % (time.time() - t0), flush=True)
o2 = objects((0, 1), 2)
print('V2 two atoms, objects <= 2 leaves:', v2(o2), '%.0fs' % (time.time() - t0), flush=True)
o23 = objects((0, 1), 3)
rng = random.Random(20261127)
sample = [tuple(rng.choice(o23) for _ in range(3)) for _ in range(200000)]
print('V2 two atoms, objects <= 3 leaves, 200000 random triples (same-degree ones checked):', v2(o23, sample), '%.0fs' % (time.time() - t0), flush=True)
print('V3 one atom, objects <= 3 leaves: associativity instances', v3(o1), '%.0fs' % (time.time() - t0), flush=True)
print('V3 two atoms, objects <= 2 leaves:', v3(o2), '%.0fs' % (time.time() - t0), flush=True)
