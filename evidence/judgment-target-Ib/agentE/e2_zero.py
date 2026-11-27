"""Agent E, task E2: stability with a formal empty object 0 adjoined (C^0). Evidence only.
In C^0 a cospan has a pullback iff some component has no cone (the pullback is then 0) or every
component has exactly one free variable (Theorem P^0). For candidate one-leaf maps p, we pull back
along many sigma: Delta -> B and count the verdicts; 'nonrep' means no pullback even in C^0."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import e1_pullbacks as P

X, dot, IDX, l_, r_, h_, Arr = P.X, P.dot, P.IDX, P.l_, P.r_, P.h_, P.Arr

SIG_B = [X, l_, r_, h_(X), h_(l_), dot(X, X), dot(X, l_), dot(l_, X), dot(IDX[0], X), dot(IDX[1], X),
         dot(IDX[0], l_), dot(IDX[1], l_), dot(dot(IDX[0], l_), X), dot(dot(IDX[1], l_), X),
         dot(X, dot(IDX[0], l_)), dot(X, dot(IDX[1], l_)), h_(dot(IDX[0], X)), h_(dot(IDX[1], X)),
         dot(IDX[1], dot(X, X)), dot(IDX[0], h_(X))]


def sigmas(B):
    """All sigma: Delta -> B with Delta of one or two leaves and payloads IDX[b].s, s in SIG_B (or x)."""
    for nd in (1, 2):
        for Delta in itertools.product(P.SORTS, repeat=nd):
            for phi in itertools.product(range(nd), repeat=len(B)):
                pools = [([X] if Delta[phi[k]] == B[k] else []) + [dot(IDX[B[k]], s) for s in SIG_B]
                         for k in range(len(B))]
                for ts in itertools.product(*pools):
                    yield Arr(list(Delta), list(B), list(zip(phi, ts)))


def run(name, p, expect_stable):
    counts = {}
    example = None
    for s in sigmas(p.cod):
        v, comps, sort = P.analyse(p, s)
        counts[v] = counts.get(v, 0) + 1
        if v == 'nonrep' and example is None:
            example = s
    stable0 = counts.get('nonrep', 0) == 0
    print('%-34s %s  stable in C^0 on this family: %-5s (expected %s)%s' % (
        name, counts, stable0, expect_stable, '' if example is None else '  e.g. along %s' % example))


r0, r1 = IDX[0], IDX[1]
run('kappa: x |-> r.x : Y1 -> Y0', Arr([1], [0], [(0, dot(r0, X))]), True)
run('x |-> r.x : Y0 -> Y0', Arr([0], [0], [(0, dot(r0, X))]), True)
run('x |-> r.h(x) : Y0 -> Y0', Arr([0], [0], [(0, dot(r0, h_(X)))]), True)
run('x |-> (l.r).(r.x) : Y0 -> Y1', Arr([0], [1], [(0, dot(r1, dot(r0, X)))]), True)
run('kappa par id : Y1 Y0 -> Y0 Y0', Arr([1, 0], [0, 0], [(0, dot(r0, X)), (1, X)]), True)
run('identity Y0', Arr([0], [0], [(0, X)]), True)
run('x |-> r.(x.x) (non-linear)', Arr([0], [0], [(0, dot(r0, dot(X, X)))]), False)
run('x |-> r.(x.(r.l)) (typed ground part)', Arr([0], [0], [(0, dot(r0, dot(X, dot(r0, l_))))]), False)
run('x |-> r.(x.l) (untyped ground part)', Arr([0], [0], [(0, dot(r0, dot(X, l_)))]), True)
run('constant r.l', Arr([0], [0], [(0, dot(r0, l_))]), False)
run('diagonal Y0 -> Y0 Y0', Arr([0], [0, 0], [(0, X), (0, X)]), False)
