"""VDT: small checks.
(1) the counting formula |[[t]]| = prod over the distinct variables v of |V_s(v)|, on every term of
    several sorts; one-value sorts are exactly the products of 1 (all sorts up to size 3).
(2) DT's five par-domain cases (d6 (B)) and pack, on my executor: membership against par-points and
    pairs of co-points, the copy law with delta_A0 par delta_A1, and the discard law."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
import nf  # noqa: E402
import terms as TM  # noqa: E402
from vx import V, ray, pad, ONE, TWO, THREE, Prod, Sum, UNIT, A_, B_, pair  # noqa: E402


def sorts_upto(n):
    out = {1: [ONE]}
    for k in range(2, n + 1):
        out[k] = []
        for a in range(1, k):
            b = k - a
            for s in out[a]:
                for t in out[b]:
                    out[k].append(Sum(s, t))
                    out[k].append(Prod(s, t))
    return [s for k in out for s in out[k]]


bad = 0
n = 0
for s in [ONE, TWO, THREE, Prod(TWO, TWO), Prod(ONE, ONE), Sum(ONE, Prod(ONE, ONE)), Prod(Prod(ONE, ONE), ONE), Prod(TWO, ONE)]:
    for t in TM.terms(s):
        n += 1
        prod = 1
        for v, ss in vx.tvars(t).items():
            prod *= len(vx.values(next(iter(ss))))
        if prod != len(vx.instances(t)):
            bad += 1
print('(1) counting formula: %d terms, %d mismatches' % (n, bad))
ss = sorts_upto(4)
onev = [s for s in ss if len(vx.values(s)) == 1]


def is_prod_of_one(s):
    return s == ONE or (s[0] == 'x' and is_prod_of_one(s[1]) and is_prod_of_one(s[2]))


print('    one-value sorts among %d sorts of size <= 4: %d; all products of 1: %s; every product of 1 one-value: %s'
      % (len(ss), len(onev), all(is_prod_of_one(s) for s in onev), all(len(vx.values(s)) == 1 for s in ss if is_prod_of_one(s))))

# (2) par-domains
rng = random.Random(55)
x2, y2, v2 = V('x', TWO), V('y', TWO), V('v', TWO)
cases = [('first projection', TWO, [[ray(+1, 'i0', x2), ray(-1, 'o', x2)], [ray(+1, 'i1', y2)]]),
         ('fresh output', TWO, [[ray(+1, 'i0', x2), ray(-1, 'o', v2)], [ray(+1, 'i1', y2)]]),
         ('partial consumer', TWO, [[ray(+1, 'i0', x2), ray(-1, 'o', x2)], [ray(+1, 'i1', A_)]]),
         ('split consumer', TWO, [[ray(+1, 'i0', x2), ray(-1, 'o', x2)], [ray(+1, 'i1', A_)], [ray(+1, 'i1', B_)]]),
         ('outputs on i1', TWO, [[ray(+1, 'i0', A_)], [ray(+1, 'i0', B_)], [ray(+1, 'i1', y2), ray(-1, 'o', y2)]]),
         ('pack', Prod(TWO, TWO), [[ray(+1, 'i0', x2), ray(+1, 'i1', y2), ray(-1, 'o', pair(x2, y2))]])]
A0 = A1 = TWO
for name, B, f in cases:
    TY = {'i0': A0, 'i1': A1, 'o': B}
    # membership: typed par-points (components renamed apart, plus correlated) x co-points of B
    pts = [[ray(-1, 'i0', a), ray(-1, 'i1', b)] for a in TM.terms(A0, 'p') for b in TM.terms(A1, 'q')]
    pts.append([ray(-1, 'i0', V('z', TWO)), ray(-1, 'i1', V('z', TWO))])
    cps = TM.copoints(B, 'o', 2)
    mem = all(vx.verdict(f, [p] + C, TY) == 'pass' for p in pts for C in cps)
    # copy with delta_A0 par delta_A1
    L = vx.wired_cut(f, vx.delta(B), [('o', 'i', B)])
    D = [[ray(+1, 'i0', V('x', A0)), ray(-1, 'c00', V('x', A0)), ray(-1, 'c10', V('x', A0))],
         [ray(+1, 'i1', V('y', A1)), ray(-1, 'c01', V('y', A1)), ray(-1, 'c11', V('y', A1))]]
    FF = vx.relabel(f, {'i0': 'j00', 'i1': 'j01', 'o': 'o0'}) + vx.relabel(f, {'i0': 'j10', 'i1': 'j11', 'o': 'o1'})
    R = vx.wired_cut(D, FF, [('c00', 'j00', A0), ('c01', 'j01', A1), ('c10', 'j10', A0), ('c11', 'j11', A1)])
    if R['infinite'] or R['overflow']:
        copy = 'RHS execution infinite (correct cyclic diagram), overflow=%s' % R['overflow']
    else:
        TY4 = {'i0': A0, 'i1': A1, 'o0': B, 'o1': B}
        sep = None
        for c0 in vx.values(A0):
            for c1 in vx.values(A1):
                for d0 in vx.values(B):
                    for d1 in vx.values(B):
                        T = [[ray(-1, 'i0', c0), ray(-1, 'i1', c1)], [ray(+1, 'o0', d0)], [ray(+1, 'o1', d1)]]
                        if vx.verdict(L['stars'], T, TY4) != vx.verdict(R['stars'], T, TY4):
                            sep = (c0, c1, d0, d1)
        copy = 'on the nose %s; separated by a tree test: %s' % (vx.canon_ps(L['stars']) == vx.canon_ps(R['stars']),
                                                               None if sep is None else ' '.join(map(vx.tstr, sep)))
    E = vx.discard(f, B)
    epsA = [[ray(+1, 'i0', V('x', A0))], [ray(+1, 'i1', V('y', A1))]]
    sepd = None
    for c0 in vx.values(A0):
        for c1 in vx.values(A1):
            T = [[ray(-1, 'i0', c0), ray(-1, 'i1', c1)]]
            if vx.verdict(E['stars'], T, {'i0': A0, 'i1': A1}) != vx.verdict(epsA, T, {'i0': A0, 'i1': A1}):
                sepd = (c0, c1)
    print('(2) %-18s member %-5s | copy: %s | discard: eps o f = %s, separated at par-point %s'
          % (name, mem, copy, vx.cstr(E['stars']), None if sepd is None else ' '.join(map(vx.tstr, sepd))))
