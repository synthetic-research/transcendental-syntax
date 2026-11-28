"""VTb c13: a non-determinate arrow whose fresh output variable has a singleton sort.
f = [+p(x:2), -q(inl(w:1))] : 2 -> 2 is not determinate (w is not in the guard). Compare it with the
determinate const_a = [+p(x), -q(inl(*))], and test delta-naturality up to ~=c:
(f x f) o delta  versus  delta o f, at {p, s0, s1}. Cover counter K = 2; random interface tests and
all closed probes."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vtb as V  # noqa: E402
import varrows as R  # noqa: E402
from vtb import ray, pair, inl, inr, STAR, ONE, TWO, A_, B_  # noqa: E402

x = R.fv(TWO, 'x')
w = V.V('w', ONE)
f = (TWO, TWO, [[ray(+1, 'p', x), ray(-1, 'q', inl(w))]])
ca = (TWO, TWO, [[ray(+1, 'p', R.fv(TWO, 'x')), ray(-1, 'q', inl(STAR))]])
print('f determinate:', R.determinate(f), '| const_a determinate:', R.determinate(ca))
rng = random.Random(13)
dec = sep = 0
for _ in range(1500):
    T = R.rand_test({'p': (+1, TWO), 'q': (-1, TWO)}, rng)
    r1, i1 = V.verdict(f[2], T, {'p': TWO, 'q': TWO}, method='cover', K=2, detail=True)
    r2, i2 = V.verdict(ca[2], T, {'p': TWO, 'q': TWO}, method='cover', K=2, detail=True)
    if i1.get('exact') is False or i2.get('exact') is False:
        continue
    dec += 1
    sep += r1 != r2
pr = sum(V.verdict(f[2], [[ray(-1, 'p', a)], [ray(+1, 'q', d)]], {'p': TWO, 'q': TWO}) !=
         V.verdict(ca[2], [[ray(-1, 'p', a)], [ray(+1, 'q', d)]], {'p': TWO, 'q': TWO})
         for a in V.values(TWO) for d in V.values(TWO))
print('f vs const_a: %d decided random tests, %d separate; closed probes separating: %d' % (dec, sep, pr))
d = R.fv(TWO, 'x')
delta = [[ray(+1, 'p', d), ray(-1, 'q0', d), ray(-1, 'q1', d)]]
lhs, _, _ = R.cut(delta, R.relabel(f[2], {'p': 'r0', 'q': 's0'}) + R.relabel(f[2], {'p': 'r1', 'q': 's1'}),
                  [('q0', 'r0', TWO), ('q1', 'r1', TWO)])
d2 = R.fv(TWO, 'y')
rhs, _, _ = R.cut(f[2], [[ray(+1, 'p2', d2), ray(-1, 's0', d2), ray(-1, 's1', d2)]], [('q', 'p2', TWO)])
print('(f x f) o delta =', V.cstr(lhs), '| delta o f =', V.cstr(rhs), '| ~ps:', V.canon_ps(lhs) == V.canon_ps(rhs))
sites = {'p': (+1, TWO), 's0': (-1, TWO), 's1': (-1, TWO)}
TY = {k: TWO for k in sites}
dec = sep = 0
for _ in range(1500):
    T = R.rand_test(sites, rng)
    r1, i1 = V.verdict(lhs, T, TY, method='cover', K=2, detail=True)
    r2, i2 = V.verdict(rhs, T, TY, method='cover', K=2, detail=True)
    if i1.get('exact') is False or i2.get('exact') is False:
        continue
    dec += 1
    sep += r1 != r2
print('(f x f) o delta vs delta o f: %d decided random tests, %d separate' % (dec, sep))
