"""TFb t0: sanity of gvh.py (VH's executor + nested sorts).
(1) regression on B4's case types: gvh.py must give VH's verdicts (imported from the unmodified
    copy ref/vh.py) on the B4 calibration tests;
(2) the typing of generated types: nested positions, two-sort names, the 'outer' and 'twosort'
    modes;
(3) points of generated types at their own location against a few tests.
Evidence only."""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(1, os.path.join(HERE, 'ref'))
import gvh as G  # noqa: E402
import vh as V   # noqa: E402  (VH's unmodified copy, for the regression only)

print('== (1) regression on B4 types: gvh vs VH (ref/vh.py) ==')
a_, b_ = V.hat('a'), V.hat('b')
x = V.Var('x', 'B')
idB = [[V.ray(+1, 'i', x), V.ray(-1, 'o', x)]]
etaB = [[V.ray(+1, 'i', a_), V.ray(-1, 'o', a_)], [V.ray(+1, 'i', b_), V.ray(-1, 'o', b_)]]
TB = {'i': 'B', 'o': 'B'}
uB, wB = V.Var('u', 'B'), V.Var('w', 'B')
tests = [[[V.ray(-1, 'i', uB)], [V.ray(+1, 'o', wB)]],
         [[V.ray(-1, 'i', a_)], [V.ray(+1, 'o', wB)]],
         [[V.ray(-1, 'i', a_), V.ray(-1, 'i', b_)], [V.ray(+1, 'o', wB)]],
         [[V.ray(-1, 'i', uB), V.ray(+1, 'o', a_)]],
         [[V.ray(-1, 'i', a_)], [V.ray(+1, 'o', b_)]],
         [[V.ray(-1, 'i', a_)], [V.ray(+1, 'o', b_)], []],
         [[V.ray(-1, 'i', V.L)], [V.ray(+1, 'o', wB)]]]
regimes = [dict(), dict(duality='D'), dict(counting='exact'), dict(partner='none'), dict(typing='none')]
agree = total = 0
for T in tests:
    for kw in regimes:
        for M in (idB, etaB):
            total += 1
            agree += V.verdict(M, T, TB, VB=8, detail=True, **kw) == G.verdict(M, T, TB, VB=8, detail=True, **kw)
print('  %d of %d (member, test, regime) verdicts and class counts identical' % (agree, total))

print()
print('== (2) typing with nested sorts ==')
TWO, ONE, S, P = G.TWO, G.ONE, G.SUM, G.PROD
T22 = P(TWO, TWO)
v2, w2, v1 = G.Var('v', TWO), G.Var('w', TWO), G.Var('v', ONE)
cases = [('pair(a, b) at 2x2', G.PAIR(G.A_, G.B_), T22),
         ('pair(v:2, v:2) at 2x2 (correlated)', G.PAIR(v2, v2), T22),
         ('pair(v:2, w:2) at 2x2', G.PAIR(v2, w2), T22),
         ('pair(v:2, *) at 2x2 (ill-sorted nested position)', G.PAIR(v2, G.STAR), T22),
         ('inl(v:2) at 2 (nested sort wrong: needs v:1)', G.INL(v2), TWO),
         ('inl(v:1) at 2', G.INL(v1), TWO),
         ('pair(v:2, v:1) at 2x1 (one name, two sorts)', G.PAIR(v2, v1), P(TWO, ONE)),
         ('pair(l, w:2) at 2x2 (R00 junk inside a pair)', G.PAIR(G.L, w2), T22)]
for nm, t, ty in cases:
    st = [[G.ray(-1, 'l', t)]]
    print('  %-48s full %-5s outer %-5s twosort %-5s nosort %-5s' %
          (nm, G.typed(st, {'l': ty}), G.typed(st, {'l': ty}, 'outer'), G.typed(st, {'l': ty}, 'twosort'),
           G.typed(st, {'l': ty}, 'nosort')))

print()
print('== (3) points of 2x2 at their own location {l} ==')
TL = {'l': T22}
eps = [[G.ray(+1, 'l', G.Var('z', T22))]]
diag = [[G.ray(+1, 'l', G.PAIR(G.Var('x', TWO), G.Var('x', TWO)))]] + \
       [[G.ray(+1, 'l', G.PAIR(c, d))] for c in (G.A_, G.B_) for d in (G.A_, G.B_) if c != d]
ground = [[G.ray(+1, 'l', c)] for c in G.gen_closed(T22)]
single_ab = [[G.ray(+1, 'l', G.PAIR(G.A_, G.B_))]]
pts = [('pair(a,b)', G.PAIR(G.A_, G.B_)), ('generic u', G.Var('u', T22)), ('pair(v,v)', G.PAIR(v2, v2)),
       ('pair(v,w)', G.PAIR(v2, w2)), ('pair(v,a)', G.PAIR(v2, G.A_))]
for nm, s in pts:
    P_ = [[G.ray(-1, 'l', s)]]
    row = []
    for tn, T in (('empty', []), ('eps', eps), ('ground split', ground), ('diagonal split', diag),
                  ('[+l(pair(a,b))]', single_ab), ('blank', [[]])):
        r, info = G.verdict(P_, T, TL, VB=8, detail=True)
        row.append('%s %s/%d' % (tn, 'P' if r else 'f', info.get('n_classes', -1)))
    print('  %-10s ' % nm + '; '.join(row))
