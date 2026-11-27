import os, sys
from collections import defaultdict
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from qlib import *
# P = x * (c1 | d1) * (c2 | d2) : leaves of P: x, c1~, d1, c2~, d2  (f = c1->d1, g = c2->d2)
P = tensor(X, lolli(X, X), lolli(X, X))
names = ['x', 'c1', 'd1', 'c2', 'd2']
nP = 5
hPP = hom(P, P); hPX = hom(P, X); hXP = hom(X, P)
print('|End P|', len(hPP), '|S(P,X)|', len(hPX), '|S(X,P)|', len(hXP))
def nm(j, src):
    return (names[j] + "'" if j < nP else names[j - nP]) if src == 'PP' else None
def showPP(h):
    return ' '.join(sorted('%s-%s' % (("in:" + names[a]) if a < nP else names[a - nP], ("in:" + names[b]) if b < nP else names[b - nP]) for a, b in h))
def showPX(q):
    return ' '.join(sorted('%s-%s' % (("in:" + names[a]) if a < nP else 'out', ("in:" + names[b]) if b < nP else 'out') for a, b in q))
for i, q in enumerate(hPX): print('pi%d:' % i, showPX(q))
print('Delta:', sorted(hXP[0]))
fib = defaultdict(list)
for h in hPP:
    fib[(hPX.index(compose(P, P, X, h, hPX[0])), hPX.index(compose(P, P, X, h, hPX[1])))].append(h)
for k, v in sorted(fib.items()):
    print('fibre over (pi%d, pi%d): %d' % (k[0], k[1], len(v)))
    for h in v: print('    ', showPP(h))
