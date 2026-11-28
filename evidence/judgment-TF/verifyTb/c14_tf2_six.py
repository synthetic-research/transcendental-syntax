"""VTb c14: TFb tf2's six 'jointly dependent members' (transcribed from tf2_universal.out), on my
executor: eps-membership at the four closed par-points, and the probes [-p0(s),-p1(t)] + [+q0(d)].
Are any of them functional (exactly one d per (s,t))? (If one were, with c jointly dependent, it
would refute the corrected form of R8.)"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vtb as V  # noqa: E402
from vtb import ray, pair, inl, inr, STAR, ONE, TWO, A_, B_, T22  # noqa: E402

e = V.V('e', ONE)
z = V.V('z', T22)
y = V.V('y', TWO)
six = [
    [[ray(+1, 'p1', B_), ray(+1, 'k', A_)], [ray(+1, 'p0', A_), ray(-1, 'k', inr(e))]],
    [[ray(+1, 'p1', A_), ray(-1, 'q0', z)], [], [ray(+1, 'p0', A_), ray(+1, 'k', A_), ray(-1, 'k', B_)]],
    [[], [ray(+1, 'p1', inl(e)), ray(-1, 'q0', pair(y, B_)), ray(+1, 'k', A_), ray(-1, 'k', inr(e))], [ray(+1, 'p0', B_)]],
    [[ray(+1, 'p1', inl(e)), ray(+1, 'k', B_), ray(-1, 'k', inl(e))], [ray(+1, 'p0', inr(e))]],
    [[ray(+1, 'p1', inl(e)), ray(-1, 'q0', z)], [], [ray(+1, 'p0', inr(e)), ray(+1, 'k', B_), ray(-1, 'k', inl(e))]],
    [[ray(+1, 'p0', B_), ray(-1, 'q0', z), ray(+1, 'k', A_)], [ray(+1, 'p1', A_), ray(-1, 'k', B_)], []],
]
TY = {'p0': TWO, 'p1': TWO, 'q0': T22, 'k': TWO}
for P in six:
    eps = all(V.verdict(P, [[ray(-1, 'p0', s), ray(-1, 'p1', t)], [ray(+1, 'q0', V.V('w', T22))]], TY)
              for s in V.values(TWO) for t in V.values(TWO))
    tab = {}
    for s in V.values(TWO):
        for t in V.values(TWO):
            tab[(V.tstr(s), V.tstr(t))] = len([d for d in V.values(T22)
                                               if V.verdict(P, [[ray(-1, 'p0', s), ray(-1, 'p1', t)],
                                                                [ray(+1, 'q0', d)]], TY)])
    print('%-75s eps-member %-5s | passing d per (s,t): %s' % (V.cstr(P), eps, tab))
