"""VET, ET's open problem 2 (bounded): TFa's and VTa's location calibrations under Resolution B's pole
(pre-concealing at the extra, case-typed sites Q before counting).  Engine: vx.py, VB = 12.
(C) TFa's cyclic test T = [+l(a),-q(a),-q'(b)] + [+l(b),-q(b),-q'(a)] + [+q(x),+q'(x)] + [] at
    L u {q, q'}, q, q' : 2, against the points of 2;
(T) random typed tests at {l : 2} u {q : 2} (and q' : 2): for each, the verdicts of all typed points
    of 2 under P_sh and under the Resolution-B pole; tree-lemma rejections (all closed points pass, a
    typed point fails), and generic-point rejections by cyclic tests, under both poles."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
from vx import V, ONE, ZERO, TWO, THREE, S, P, UNIT, A_, B_  # noqa: E402
from vxlib import R, pad  # noqa: E402

pts = [A_, B_, V('v', TWO), vx.inl(V('x', ONE)), vx.inr(V('x', ONE))]
TY = {'l': TWO, 'q': TWO, 'q2': TWO}


def verdicts(T, conceal):
    return [vx.verdict([(R(-1, 'l', t),)], T, TY, VB=12, conceal_at=({'q', 'q2'} if conceal else None))
            for t in pts]


x = V('xT', TWO)
cyc = [(R(1, 'l', A_), R(-1, 'q', A_), R(-1, 'q2', B_)), (R(1, 'l', B_), R(-1, 'q', B_), R(-1, 'q2', A_)),
       (R(1, 'q', x), R(1, 'q2', x)), ()]
print('(C) cyclic test, points a, b, v, inl(x), inr(x):')
print('    P_sh        :', verdicts(cyc, False))
print('    Resolution B:', verdicts(cyc, True))

rng = random.Random(4242)
terms2 = [A_, B_, V('y', TWO), vx.inl(V('z', ONE)), vx.inr(V('z', ONE))]


def rand_test():
    T = []
    for _ in range(rng.randint(1, 3)):
        st = []
        for _ in range(rng.randint(1, 3)):
            site = rng.choice(['l', 'l', 'q', 'q', 'q2'])
            sign = 1 if site == 'l' else rng.choice([1, -1])
            st.append(R(sign, site, rng.choice(terms2)))
        T.append(tuple(st))
    if rng.random() < 0.3:
        T.append(())
    return T


stats = {'tests': 0, 'changed_by_B': 0}
for pole in ('P_sh', 'B'):
    stats['tree_reject_' + pole] = 0
    stats['cyclic_generic_reject_' + pole] = 0
    stats['in_basis_perp_' + pole] = 0
seen = set()
for _ in range(4000):
    T = rand_test()
    k = vx.ps_form([(s, None) for s in T])
    if k in seen:
        continue
    seen.add(k)
    if not vx.typed(T, TY):
        continue
    stats['tests'] += 1
    vs = {}
    for pole in ('P_sh', 'B'):
        vs[pole] = verdicts(T, pole == 'B')
    if vs['P_sh'] != vs['B']:
        stats['changed_by_B'] += 1
    for pole in ('P_sh', 'B'):
        v = vs[pole]
        if v[0] == 'pass' and v[1] == 'pass':
            stats['in_basis_perp_' + pole] += 1
            # skeleton of the generic point's component: tree or cycle (P_sh's union)
            X = [(R(-1, 'l', V('v', TWO)),)] + T
            if pole == 'B':
                keep = vx.conceal_indices([tuple(s) for s in X], {'q', 'q2'}, TY)
                X = [X[i] for i in keep]
            Pt = vx.partners([tuple(s) for s in X], TY)
            alt, ok, why = vx.h3c([tuple(s) for s in X], [0] + [1] * (len(X) - 1), TY, Pt)
            if not ok:
                continue
            # cyclic iff a correct-or-not diagram search finds a cycle: use the skeleton edge count
            nodes = set()
            edges = set()
            comp = {0}
            frontier = [0]
            while frontier:
                i = frontier.pop()
                for p in range(len(X[i])):
                    for (j, q) in Pt[(i, p)]:
                        a, b = vx.port(alt, X, i, p), vx.port(alt, X, j, q)
                        edges.add(frozenset([a, b]))
                        if j not in comp:
                            comp.add(j)
                            frontier.append(j)
            verts = {('A',) + alt[i] if i in alt else ('S', i) for i in comp}
            tree = len(edges) == len(verts) - 1
            typed_fail = any(vv != 'pass' for vv in v[2:])
            if tree and typed_fail:
                stats['tree_reject_' + pole] += 1
            if not tree and v[2] != 'pass':
                stats['cyclic_generic_reject_' + pole] += 1
print('(T)', stats)

print('vx verdict counters (overflow counted apart):', vx.STATS)
