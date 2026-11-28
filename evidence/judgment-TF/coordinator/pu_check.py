"""Coordinator check of VTb's P_u: a counterexample to my corrected R8 (with the eps hypothesis),
using untyped internal sites k, k2 and a typed internal site m. Built here from VTb's description,
not from VTb's code, and run on TFb's executor gvh.py. Evidence only."""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
for _d in ('checks-TFb', 'TFb'):
    if os.path.isfile(os.path.join(os.path.dirname(HERE), _d, 'gvh.py')):
        sys.path.insert(0, os.path.join(os.path.dirname(HERE), _d))
        break
import gvh as G  # noqa: E402
from gvh import Var, Fn, Cst, ray, cstr, verdict, TWO, PROD, PAIR, A_, B_, gen_closed  # noqa: E402

T22 = PROD(TWO, TWO)
TY = {'p0': TWO, 'p1': TWO, 'q0': T22, 'm': PROD(T22, TWO)}     # k, k2: untyped (R00) sites
ca, cb, j = Cst('ca'), Cst('cb'), Cst('j')


def h(t):
    return Fn('h', t)


def c_of(x):
    return ca if x == A_ else cb


CP2, CP22 = gen_closed(TWO), gen_closed(T22)
P = [[ray(+1, 'p0', x), ray(+1, 'k', h(c_of(x)))] for x in CP2]
P += [[ray(+1, 'p1', y), ray(+1, 'k2', h(c_of(y)))] for y in CP2]
for e in CP22:
    e1, e2 = e[2]
    P.append([ray(+1, 'm', PAIR(e, A_)), ray(-1, 'q0', e), ray(-1, 'k', h(c_of(e1))), ray(-1, 'k2', j)])
    P.append([ray(+1, 'm', PAIR(e, B_)), ray(-1, 'q0', e), ray(-1, 'k', j), ray(-1, 'k2', h(c_of(e2)))])
P.append([ray(-1, 'm', Var('z', PROD(T22, TWO)))])
print('stars:', len(P), ' typed:', G.typed(P, TY))


def par(s, t):
    return [[ray(-1, 'p0', s), ray(-1, 'p1', t)]]


eps = [[ray(+1, 'q0', Var('w', T22))]]
split = [[ray(+1, 'q0', d)] for d in CP22]
for VB in (10, 12):
    ok = True
    for s in CP2:
        for t in CP2:
            for d in CP22:
                r, info = verdict(P, par(s, t) + [[ray(+1, 'q0', d)]], TY, VB=VB, detail=True)
                if r != (d == PAIR(s, t)):
                    ok = False
                    print('  mismatch', G.tstr(s), G.tstr(t), G.tstr(d), info)
                if r:
                    print('  VB=%d pass at s=%s t=%s d=%s: %s' % (VB, G.tstr(s), G.tstr(t), G.tstr(d), info))
    print('VB=%d: passes exactly at d = pair(s, t): %s' % (VB, ok))
for s in CP2:
    for t in CP2:
        res = [verdict(P, par(s, t) + T, TY, VB=12, detail=True) for T in (eps, [], split)]
        print('s=%s t=%s: eps %s, empty %s, ground split %s' % (G.tstr(s), G.tstr(t),
              *[(r, i.get('n_classes'), i.get('overflow')) for r, i in res]))
