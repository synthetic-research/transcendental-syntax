"""VGC v0: smoke tests of my executor vgx against gcx (GC's ground-relation counter) and VTb's
unmodified vtb.py, on GC's g0 tests, then GC's (K1)-(K3) examples recomputed on vgx."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vbridge as BR
import vgx as X
from vgx import var, a, b, pr, UNIT, ONE, TWO, T22
G = BR.G

x, v, w = var('x', TWO), var('v', TWO), var('w', TWO)
TY = {'p': TWO, 'q': TWO}
idB = [(((+1, 'p', x), (-1, 'q', x)), None)]
etaB = [(((+1, 'p', a), (-1, 'q', a)), None), (((+1, 'p', b), (-1, 'q', b)), None)]
etaL = [(st, 'e') for st, _ in etaB]
tests = {
    'gen+eps': [(((-1, 'p', v),), None), (((+1, 'q', w),), None)],
    'gen+[a]': [(((-1, 'p', v),), None), (((+1, 'q', a),), None)],
    'a+[a]': [(((-1, 'p', a),), None), (((+1, 'q', a),), None)],
    'a+[b]': [(((-1, 'p', a),), None), (((+1, 'q', b),), None)],
    'a+[b]+[]': [(((-1, 'p', a),), None), (((+1, 'q', b),), None), ((), None)],
    'relay[-p(u),+q(a)]': [(((-1, 'p', v), (+1, 'q', a)), None)],
    'relay[-p(u),+q(u)]': [(((-1, 'p', v), (+1, 'q', v)), None)],
    'relay[-p(u),+q(u)]+[]': [(((-1, 'p', v), (+1, 'q', v)), None), ((), None)],
    'empty': [],
    'gen+split': [(((-1, 'p', v),), None), (((+1, 'q', a),), None), (((+1, 'q', b),), None)],
    'gen+labcover': [(((-1, 'p', v),), None), (((+1, 'q', w),), 'c'), (((+1, 'q', a),), 'c')],
}
n = agree = 0
for name, T in tests.items():
    for mname, M in [('id', idB), ('eta', etaB), ('eta_lab', etaL)]:
        mine, mi = X.verdict(M, T, TY, VB=8, detail=True)
        g = G.verdict(BR.c_to_g(M), BR.c_to_g(T), BR.TY_to_g(TY))
        ok = (mine == g) or (mine == 'unknown')
        line = '%-22s %-8s vgx=%-8s %-36s gcx=%s' % (name, mname, mine, mi, g)
        if all(l is None for _, l in M + T):
            wv, wi = BR.vtb_verdict(M, T, TY)
            line += '  vtb=%s' % wv
            ok = ok and (wv == g)
        n += 1
        agree += ok
        print(line)
print('agreement:', agree, '/', n)

print('=' * 90)
u1 = var('u', ONE)
v2 = var('v', TWO)
f = [(((+1, 'p', u1), (-1, 'q', v2)), None)]
eta2 = etaB
g2 = [(((+1, 'p', a), (-1, 'q', pr(a, b))), None), (((+1, 'p', b), (-1, 'q', pr(b, a))), None)]
for name, g, C in [('K1  g = eta_2', eta2, TWO), ("K1' g' = [a->ab, b->ba]", g2, T22)]:
    plain, i1 = X.compose(g, f, ONE, TWO, C, sliced=False)
    sl, i2 = X.compose(g, f, ONE, TWO, C, sliced=True)
    print(name)
    print('   plain Ex =', X.show_c(plain), i1)
    U = X.Union([(plain, 'M')], {'p': ONE, 'q': C})
    print('   plain Ex in U_c:', U.check(), U.why)
    print('   Ex_sl    =', X.show_c(sl))
    print('   R(Ex_sl) =', sorted((X.show(c), X.show(d)) for c, d in X.rel(sl)))
    TYo = {'p': ONE, 'q': C}
    for tn, T in [('[-p(*)]+eps', [(((-1, 'p', UNIT),), None), (((+1, 'q', var('e', C)),), None)]),
                  ('[-p(*)]', [(((-1, 'p', UNIT),), None)])]:
        print('   %-14s plain: %-40s sl: %s' % (tn, X.verdict(plain, T, TYo, detail=True),
                                                X.verdict(sl, T, TYo, detail=True)))
# K2
print('K2: generic point v:2 against eta_2, and K3: pair(v,v) against pi_1 and its ground split')
gen = [(((-1, 'pt', v2),), None)]
pl, _ = X.apply(eta2, gen, TWO, TWO, sliced=False)
sl, _ = X.apply(eta2, gen, TWO, TWO, sliced=True)
print('   K2 plain Ex =', X.show_c(pl), '  Ex_sl =', X.show_c(sl))
TYq = {'q': TWO}
for tn, T in [('empty', []), ('eps', [(((+1, 'q', var('e', TWO)),), None)]), ('[+q(a)]', [(((+1, 'q', a),), None)]),
              ('split', [(((+1, 'q', a),), None), (((+1, 'q', b),), None)])]:
    zk = var('zk', TWO)
    Kp = [(((+1, 'pt', zk), (-1, 'p', zk)), None)]
    lhs = X.verdict(eta2, gen + Kp + T, {'pt': TWO, 'p': TWO, 'q': TWO}, detail=True)
    print('   test %-8s unexecuted %-30s plain %-50s sl %s' % (
        tn, lhs, X.verdict(pl, T, TYq, detail=True), X.verdict(sl, T, TYq, detail=True)))
x2, y2 = var('x', TWO), var('y', TWO)
pi1 = [(((+1, 'p', pr(x2, y2)), (-1, 'q', x2)), None)]
gs = [(((+1, 'p', pr(c, d)), (-1, 'q', c)), None) for c in (a, b) for d in (a, b)]
ptvv = [(((-1, 'pt', pr(v2, v2)),), None)]
for nm, F in [('pi_1', pi1), ('ground split', gs)]:
    pl, _ = X.apply(F, ptvv, T22, TWO, sliced=False)
    sl, _ = X.apply(F, ptvv, T22, TWO, sliced=True)
    print('   K3 %-12s at pair(v,v): plain Ex = %-22s (vs empty: %s)   Ex_sl = %-26s (vs empty: %s) U = %s' % (
        nm, X.show_c(pl), X.verdict(pl, [], TYq), X.show_c(sl), X.verdict(sl, [], TYq),
        sorted(X.show(c) for c in X.pointset(sl))))
# id_2 vs eta_2 at the generic point
for nm, F in [('id_2', idB), ('eta_2', eta2)]:
    pl, _ = X.apply(F, gen, TWO, TWO, sliced=False)
    print('   smallest K3: %-6s at v:2: plain Ex = %s, against empty: %s' % (nm, X.show_c(pl), X.verdict(pl, [], TYq, detail=True)))
