"""VTb c12: R19's remark "pair(v,v) is not the image of the generic point under a delta-composite
... it cannot come from delta through a fixed constellation (R8)". Take the separable C_c arrow
X = [+p0(x), -o(pair(x,x))] + [+p1(y)] : 2 par 2 -> 2x2 (output attached to p0; it is a member).
Compute X o delta by my execution, and its image of the generic point."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vtb as V  # noqa: E402
import varrows as R  # noqa: E402
import vterms  # noqa: E402
from vtb import ray, pair, ONE, TWO, PRD, A_, B_, T22  # noqa: E402

x, y = R.fv(TWO, 'x'), R.fv(TWO, 'y')
X = [[ray(+1, 'p0', x), ray(-1, 'o', pair(x, x))], [ray(+1, 'p1', y)]]
TYs = {'p0': TWO, 'p1': TWO, 'o': T22}
pts = [(s, t) for s in V.values(TWO) + [R.fv(TWO, 'g')] for t in V.values(TWO) + [R.fv(TWO, 'h')]]
vv = R.fv(TWO, 'v')
pts.append((vv, vv))
cops = [[], [[ray(+1, 'o', R.fv(T22, 'e'))]], [[ray(+1, 'o', c)] for c in V.values(T22)]]
mem = all(V.verdict(X, [[ray(-1, 'p0', s), ray(-1, 'p1', t)]] + C, TYs) for (s, t) in pts for C in cops)
print('X =', V.cstr(X), '| member of |- (2 par 2)^perp, 2x2 (typed par-points x co-points):', mem)
d = R.fv(TWO, 'x')
delta = [[ray(+1, 'p', d), ray(-1, 'q0', d), ray(-1, 'q1', d)]]
comp, n, fr = R.cut(delta, X, [('q0', 'p0', TWO), ('q1', 'p1', TWO)])
print('X o delta =', V.cstr(comp), '(frozen %d)' % fr)
z = R.fv(TWO, 'z')
img = V.execute([[ray(-1, 'c', R.fv(TWO, 'v'))], [ray(+1, 'c', z), ray(-1, 'p', z)]] + comp, VB=6)[0]
print('image of the generic point under X o delta:', V.cstr(img))
