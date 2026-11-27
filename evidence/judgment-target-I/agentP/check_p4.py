"""Agent P, check E (P4, evidence only).

E1. Generalised points that are fibre-mates. At |- X(x)X, X, X^perp, X^perp, X^perp (A = X(x)X at leaves
    0, 1), the linear G-nets over one correct linking with two groupings: two points p, q of X(x)X at
    the stage (X^perp, X, X, X). Families (codes) on X(x)X:
      F1 = the identity of X(x)X, on |- X^perp (par) X^perp, X(x)X;
      F2 = a linear G-net of |- X^perp (par) X^perp, X, X (no tensor: one star).
    Composition is agent M's static fusion (equal to execution under hMGU: netCompP_eq_netCompE).
    Expected [hand]: F1 o p != F1 o q; F2 o p == F2 o q (a single star, the same linking).
    Also a universe test separating p and q (M2.9's case-1 shape).
E2. Realisers of an atom. F3 = [-0(y), -1(x), +2(x)] on |- X^perp, Y^perp (par) Y (a lone leaf at the
    input): check that it is a G-net, and that its cut with the two atom points [+0(X)], [+0(r.W)]
    gives one output (the family is constant on them), while the identity separates them.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'evalM'))
from gnets import Sequent, gnets, net_constellation, is_tree
from phase2 import fuse, fibre
from stellar import orthogonal, colour
from disp import output
from terms_util import dot, V, LL, RR

X, Xd = ('a', 0, 1), ('a', 0, -1)
Y, Yd = ('a', 1, 1), ('a', 1, -1)
T_ = lambda a, b: ('t', a, b)
P_ = lambda a, b: ('p', a, b)

# ---------------- E1 ----------------
s1 = Sequent([T_(X, X), X, Xd, Xd, Xd])
nets1 = gnets(s1, linear_only=True)
by_pairing = {}
for P, C in nets1:
    by_pairing.setdefault(frozenset(C), []).append((P, C))
fibres2 = {pi: ns for pi, ns in by_pairing.items() if len(ns) >= 2}
print('E1: linear G-nets of |- X(x)X, X, X^perp^3:', len(nets1), '; pairings with >= 2 groupings:',
      len(fibres2))
pi, (p, q) = next(iter(fibres2.items()))[0], next(iter(fibres2.values()))[:2]
print('   linking', sorted(sorted(c) for c in pi))
print('   p stars', sorted(sorted(b) for b in p[0]), '  q stars', sorted(sorted(b) for b in q[0]))

sF1 = Sequent([P_(Xd, Xd), T_(X, X)])
F1s = [n for n in gnets(sF1, linear_only=True)
       if sorted(sorted(c) for c in n[1]) == [[0, 2], [1, 3]]]
sF2 = Sequent([P_(Xd, Xd), X, X])
F2s = gnets(sF2, linear_only=True)
print('   identity F1 found:', len(F1s) == 1, '; linear G-nets F2 of |- X^perp par X^perp, X, X:', len(F2s))
F1 = F1s[0]


def comp(net, s, F, sF):
    P, C, vb, cc, cyc = fuse(2, s, net, sF, F)
    return (frozenset(P), frozenset(C), vb, cc, cyc)


for name, F, sF in [('F1 (identity)', F1, sF1)] + [('F2#%d' % k, f, sF2) for k, f in enumerate(F2s)]:
    cp, cq = comp(p, s1, F, sF), comp(q, s1, F, sF)
    print('   %-14s F.p == F.q: %s   (stars of F.p: %s)' % (name, cp[:2] == cq[:2],
          sorted(sorted(b) for b in cp[0])))

# a universe test separating p and q: one block q0 = {a, b} + one leaf of each other star of p
L1 = set(range(s1.n))
Pp = [sorted(b) for b in p[0]]
Pq = [sorted(b) for b in q[0]]
sep = None
for blk in Pq:
    for a in blk:
        for b in blk:
            if a < b and not any(a in B and b in B for B in Pp):
                sep = (a, b)
                break
        if sep:
            break
    if sep:
        break
a, b = sep
others = [B[0] for B in Pp if a not in B and b not in B]
q0 = sorted({a, b} | set(others))
T = [[('s', -s1.sign[j], j, LL) for j in q0]] + [[('s', -s1.sign[j], j, LL)] for j in range(s1.n)
                                                 if j not in q0]
Np, Nq = net_constellation(s1, p), net_constellation(s1, q)
print('   case-1 test, block', q0, ': p passes', orthogonal(L1, T, Np)[0], '; q passes',
      orthogonal(L1, T, Nq)[0])

# ---------------- E2 ----------------
s3 = Sequent([Xd, P_(Yd, Y)])   # the base atom is X = X_0 (its points: [+0(X)], [+0(Z.W)], [+0(r.W)])
nets3 = gnets(s3)
F3 = [[('s', -1, 0, V(5)), ('s', -1, 1, V(6)), ('s', 1, 2, V(6))]]
lone = [n for n in nets3 if frozenset([0]) in n[1]]
print('E2: G-nets of |- X^perp, Y^perp par Y:', len(nets3), '; with leaf 0 a lone class:', len(lone),
      [(sorted(sorted(b) for b in n[0]), sorted(sorted(c) for c in n[1])) for n in lone])
L3 = {0, 1, 2}
pts = {'X': V(0), 'Z.W': dot(V(0), V(1)), 'r.W': dot(RR, V(0))}
for k, t in pts.items():
    g = [[('s', 1, 0, t)]]
    print('   point', k, ': output of [+0(t)] (+) F3 =', output(g, F3, L3))
# the identity family separates them: [+0(t)] cut with the identity wire is [+0'(t)]: output
idw = [[('s', -1, 0, V(5)), ('s', 1, 1, V(5))]]   # identity |- Y^perp, Y at leaves 0, 1
for k, t in pts.items():
    g = [[('s', 1, 0, t)]]
    print('   point', k, ': output of [+0(t)] (+) id =', output(g, idw, {0, 1}))
