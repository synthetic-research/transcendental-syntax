"""Coordinator check of TFb's R8, behavioural form. Evidence only.
Claim checked: 'Let P be any typed constellation, internal sites allowed. If for all closed s, t, d,
P passes [-p0(s), -p1(t)] + [+q0(d)] exactly when d = c(s, t), then c depends on one argument.'
Candidate counterexample (the negative mechanism): the par-point and Y form a double link (a cycle);
Y relays (s, d1, t, d2) to an internal case-typed site k, where a partial split Z accepts exactly the
tuples with d != pair(s, t). So the cycle is solvable (infinitely many classes) iff d != pair(s, t),
and a blank star supplies the one class when the cycle is unsolvable."""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
for _d in ('checks-TFb', 'TFb'):          # the scratchpad layout, or the evidence layout
    if os.path.isfile(os.path.join(os.path.dirname(HERE), _d, 'gvh.py')):
        sys.path.insert(0, os.path.join(os.path.dirname(HERE), _d))
        break
import gvh as G  # noqa: E402
from gvh import Var, ray, cstr, verdict, TWO, PROD, PAIR, A_, B_, gen_closed  # noqa: E402

T22 = PROD(TWO, TWO)
TY = {'p0': TWO, 'p1': TWO, 'q0': T22, 'k': PROD(T22, T22)}
x, y, u, v = (Var(n, TWO) for n in 'xyuv')
w = Var('w', T22)
Y = [ray(+1, 'p0', x), ray(+1, 'p1', y), ray(-1, 'q0', PAIR(u, v)),
     ray(-1, 'k', PAIR(PAIR(x, u), PAIR(y, v)))]
guards = [PAIR(PAIR(A_, B_), w), PAIR(PAIR(B_, A_), w),
          PAIR(PAIR(A_, A_), PAIR(A_, B_)), PAIR(PAIR(A_, A_), PAIR(B_, A_)),
          PAIR(PAIR(B_, B_), PAIR(A_, B_)), PAIR(PAIR(B_, B_), PAIR(B_, A_))]
Z = [[ray(+1, 'k', g)] for g in guards]
P = [Y] + Z + [[]]
closed = gen_closed(TWO)
CP22 = gen_closed(T22)


def par(s, t):
    return [[ray(-1, 'p0', s), ray(-1, 'p1', t)]]


eps = [[ray(+1, 'q0', Var('w', T22))]]
print('P =', cstr(P))
print('typed:', G.typed(P, TY))
for VB in (6, 8, 10):
    ok_all = True
    for s in closed:
        for t in closed:
            row = []
            for d in CP22:
                r, info = verdict(P, par(s, t) + [[ray(+1, 'q0', d)]], TY, VB=VB, detail=True)
                row.append((G.tstr(d), r, info.get('n_classes'), info.get('overflow'), info.get('why')))
                if r != (d == PAIR(s, t)):
                    ok_all = False
            print('VB=%d s=%s t=%s:' % (VB, G.tstr(s), G.tstr(t)),
                  '; '.join('%s %s (cls %s, ovf %s%s)' % (a, 'PASS' if b else 'fail', c, o,
                                                         ', ' + wy if wy else '') for a, b, c, o, wy in row))
    print('VB=%d: passes exactly at d = pair(s, t): %s' % (VB, ok_all))
for s in closed:
    for t in closed:
        r1, i1 = verdict(P, par(s, t) + eps, TY, VB=8, detail=True)
        r0, i0 = verdict(P, par(s, t), TY, VB=8, detail=True)
        print('s=%s t=%s: eps %s %s; empty %s %s' % (G.tstr(s), G.tstr(t), r1, i1, r0, i0))
