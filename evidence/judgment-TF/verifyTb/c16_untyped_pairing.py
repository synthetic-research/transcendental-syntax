"""VTb c16: a candidate counterexample to the CORRECTED form of R8 (epsilon hypothesis), using two
internal UNTYPED (R00) sites k, k2 and one internal case-typed site m.
  S_A, a split at p0:  A_a = [+p0(a), +k(h(ca))],   A_b = [+p0(b), +k(h(cb))]
  S_B, a split at p1:  B_a = [+p1(a), +k2(h(ca))],  B_b = [+p1(b), +k2(h(cb))]
  W, a split at m (8 alternatives), for each closed e = pair(e1, e2) of 2x2:
     yA_e = [+m(pair(e, a)), -o(e), -k(h(c_e1)), -k2(j)]
     yB_e = [+m(pair(e, b)), -o(e), -k(j), -k2(h(c_e2))]
  M = [-m(z)], z : (2x2)x2.
ca, cb, j are R00 constants, h an R00 unary symbol: at the untyped sites duality reads payloads, so
yA_e's -k ray is dual only to A_{e1}'s +k ray, and its -k2(j) ray has no partner (likewise yB_e).
Prediction by hand: against [-p0(s), -p1(t)] + [+o(d)] the only saturated diagrams form ONE shape, a
9-vertex tree with one par-point and TWO consumer copies (one under each side), correct iff d1 = s and
d2 = t. So P passes exactly at d = pair(s, t), and passes eps, the empty test and the splits at o.
Checked on my brute enumerator (VB 10, 12) and on copies of gvh.py and tfsorts.py (VB 10, 12)."""
import itertools
import os
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vtb as V  # noqa: E402
import bridge as Bg  # noqa: E402
from vtb import ray, pair, inl, inr, STAR, ONE, TWO, PRD, A_, B_, T22  # noqa: E402

MT = PRD(T22, TWO)
TY = {'p0': TWO, 'p1': TWO, 'o': T22, 'm': MT}
c = {A_: V.F('ca'), B_: V.F('cb')}
h = lambda t: V.F('h', t)  # noqa: E731
J = V.F('j')
P = [[ray(+1, 'p0', A_), ray(+1, 'k', h(c[A_]))], [ray(+1, 'p0', B_), ray(+1, 'k', h(c[B_]))],
     [ray(+1, 'p1', A_), ray(+1, 'k2', h(c[A_]))], [ray(+1, 'p1', B_), ray(+1, 'k2', h(c[B_]))]]
for e in V.values(T22):
    e1, e2 = e[2]
    P.append([ray(+1, 'm', pair(e, A_)), ray(-1, 'o', e), ray(-1, 'k', h(c[e1])), ray(-1, 'k2', J)])
    P.append([ray(+1, 'm', pair(e, B_)), ray(-1, 'o', e), ray(-1, 'k', J), ray(-1, 'k2', h(c[e2]))])
P.append([ray(-1, 'm', V.V('z', MT))])
print('P has %d stars; typed: %s' % (len(P), V.typed(P, TY)))


def par(s, t):
    return [[ray(-1, 'p0', s), ray(-1, 'p1', t)]]


deciders = [('mine brute VB10', lambda M, T: V.verdict(M, T, TY, method='brute', VB=10, detail=True)),
            ('mine brute VB12', lambda M, T: V.verdict(M, T, TY, method='brute', VB=12, detail=True)),
            ('mine cover/fallback', lambda M, T: V.verdict(M, T, TY, method='cover', VB=12, detail=True)),
            ('gvh VB10', lambda M, T: Bg.gvh_verdict(M, T, TY, VB=10)),
            ('gvh VB12', lambda M, T: Bg.gvh_verdict(M, T, TY, VB=12)),
            ('tfsorts VB12', lambda M, T: Bg.tfa_verdict(M, T, TY, VB=12))]
vals = V.values(TWO)
for name, dec in deciders:
    ok = True
    rows = []
    for s in vals:
        for t in vals:
            for d in V.values(T22):
                r, info = dec(P, par(s, t) + [[ray(+1, 'o', d)]])
                rows.append(r)
                if r != (d == pair(s, t)):
                    ok = False
    print('%-20s passes exactly at d = pair(s,t): %s   (passes: %d of 16)' % (name, ok, sum(rows)))
r, info = deciders[1][1](P, par(A_, B_) + [[ray(+1, 'o', pair(A_, B_))]])
print('  detail at (a, b, pair(a,b)), brute VB12:', info)
r, info = deciders[1][1](P, par(A_, B_) + [[ray(+1, 'o', pair(B_, B_))]])
print('  detail at (a, b, pair(b,b)), brute VB12:', info)
# the sequent's tests: typed par-points (closed, generic, correlated) x co-points of 2x2
v = V.V('v', TWO)
pts = [(s, t) for s in vals + [V.V('g', TWO)] for t in vals + [V.V('hh', TWO)]] + [(v, v)]
cops = [('empty', []), ('eps', [[ray(+1, 'o', V.V('w', T22))]]),
        ('eps-expanded', [[ray(+1, 'o', pair(V.V('x1', TWO), V.V('x2', TWO)))]]),
        ('ground split', [[ray(+1, 'o', e)] for e in V.values(T22)]),
        ('diagonal split', [[ray(+1, 'o', pair(V.V('x3', TWO), V.V('x3', TWO)))], [ray(+1, 'o', pair(A_, B_))],
                            [ray(+1, 'o', pair(B_, A_))]])]
for name, dec in deciders[1:2] + deciders[4:6]:
    res = {}
    for nm, C in cops:
        res[nm] = sum(dec(P, par(s, t) + C)[0] for (s, t) in pts)
    print('%-20s sequent tests passed (of %d par-points each): %s' % (name, len(pts), res))
# the brute enumerator's diagrams at one passing probe: vertex counts and consumer copies
X = [list(st) for st in P] + par(A_, B_) + [[ray(+1, 'o', pair(A_, B_))]]
Pm = V.partner_map(X, TY)
ds, ovf = V.brute_diagrams(X, Pm, VB=12)
cons = len(X) - 1
par_i = len(X) - 2
print('  correct saturated diagrams at (a,b,pair(a,b)): %d (overflow %s); vertices %s; par-point copies %s; '
      'consumer copies %s' % (len(ds), ovf, [len(dd[0]) for dd in ds], [dd[0].count(par_i) for dd in ds],
                              [dd[0].count(cons) for dd in ds]))
# its execution against a closed par-point relayed by K (ES2022 duality): not a point
z0, z1 = V.V('z0', TWO), V.V('z1', TWO)
X = [[ray(-1, 'c0', A_), ray(-1, 'c1', B_)], [ray(+1, 'c0', z0), ray(-1, 'p0', z0)],
     [ray(+1, 'c1', z1), ray(-1, 'p1', z1)]] + [list(st) for st in P]
stars, ovf, n = V.execute(X, VB=12)
print('  Ex(pi(a,b) + K + P): %d stars, overflow %s: %s' % (len(stars), ovf, V.cstr(stars)))
