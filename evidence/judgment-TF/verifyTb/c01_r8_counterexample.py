"""VTb c01: the coordinator's R8 counterexample, rebuilt from its description and run on my own
executor (vtb.py), with both class counters. Also checks the universe membership by hand-level
facts: typing, the split's shape, H3_c, and the blank star."""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vtb as V  # noqa: E402
from vtb import ray, pair, A_, B_, TWO, T22, PRD

TY = {'p0': TWO, 'p1': TWO, 'o': T22, 'k': PRD(T22, T22)}
x, y, u, v = (V.V(n, TWO) for n in 'xyuv')
w = V.V('w', T22)
Y = [ray(+1, 'p0', x), ray(+1, 'p1', y), ray(-1, 'o', pair(u, v)),
     ray(-1, 'k', pair(pair(x, u), pair(y, v)))]
guards = [pair(pair(A_, B_), w), pair(pair(B_, A_), w)]
for c in (A_, B_):
    for e, e2 in ((A_, B_), (B_, A_)):
        guards.append(pair(pair(c, c), pair(e, e2)))
Z = [[ray(+1, 'k', g)] for g in guards]
P = [Y] + Z + [[]]
print('P =', V.cstr(P))
# the split accepts exactly the tuples pair(pair(s,d1),pair(t,d2)) with pair(d1,d2) != pair(s,t)
acc = set()
for g in guards:
    acc |= V.inst(g)
ok = True
for s, t, d1, d2 in itertools.product((A_, B_), repeat=4):
    tup = pair(pair(s, d1), pair(t, d2))
    if (tup in acc) != (pair(d1, d2) != pair(s, t)):
        ok = False
print('split accepts exactly d != pair(s,t):', ok, '| accepted tuples:', len(acc), 'of 16')
print('guards pairwise non-unifiable:',
      all(not V.unifiable(g1, g2) for g1, g2 in itertools.combinations(guards, 2)))
print('typed (P alone):', V.typed(P, TY))


def par(s, t):
    return [[ray(-1, 'p0', s), ray(-1, 'p1', t)]]


vals = V.values(TWO)
d22 = V.values(T22)
for method, kw in (('cover', {'K': 3}), ('brute', {'VB': 8}), ('brute', {'VB': 10})):
    allok = True
    rows = []
    for s in vals:
        for t in vals:
            for d in d22:
                r, info = V.verdict(P, par(s, t) + [[ray(+1, 'o', d)]], TY, method=method,
                                    detail=True, **kw)
                rows.append((V.tstr(s), V.tstr(t), V.tstr(d), r, info))
                if r != (d == pair(s, t)):
                    allok = False
    print('[%s %s] passes exactly at d = pair(s,t): %s' % (method, kw, allok))
    for row in rows[:4]:
        print('   ', row)
# epsilon and the empty consumer
for method, kw in (('cover', {'K': 3}), ('brute', {'VB': 8})):
    for s in vals:
        for t in vals:
            r1, i1 = V.verdict(P, par(s, t) + [[ray(+1, 'o', V.V('e', T22))]], TY, method=method,
                               detail=True, **kw)
            r0, i0 = V.verdict(P, par(s, t), TY, method=method, detail=True, **kw)
            print('[%s] s=%s t=%s: eps %s %s; empty %s %s' % (method, V.tstr(s), V.tstr(t), r1, i1,
                                                               r0, i0))
# without the blank star: never passes (the cycle has 0 or infinitely many classes)
P2 = [Y] + Z
cnt = sum(V.verdict(P2, par(s, t) + [[ray(+1, 'o', d)]], TY) for s in vals for t in vals for d in d22)
print('without the blank star, passes:', cnt, 'of 16')
# the 1-sheet and 2-sheet covers at d = pair(s,t) are unsolvable for every choice (hand: each copy
# of Y sees the same closed tuple); check that no cover up to 4 sheets is solvable
r, info = V.verdict(P, par(A_, B_) + [[ray(+1, 'o', pair(A_, B_))]], TY, method='cover', K=4,
                    detail=True)
print('K=4 at (a,b,pair(a,b)):', r, info)
