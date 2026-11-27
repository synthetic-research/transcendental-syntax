"""Checks 1-6: self-orthogonality and self-duality in the four regimes (small spaces)."""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from regimes import *

X_, Y_ = V('X'), V('Y')
a, b = C('a'), C('b')

# 1. R00 Theorem A
sp = constellations(['p', 'q'], [X_, a, b], [True, False], 2, 2)
bad = [c for c in sp if c and one_class(c, c, False)]
print('1. R00: constellations', len(sp), 'self-orthogonal:', len(bad))

# 2. R10 self-orthogonal iff one star with exactly one site ray
sp10 = constellations(['p', 'q'], [X_, a, b, F(X_)], [True], 2, 2, allow_empty_star=True)
mism = []
cnt = 0
for c in sp10:
    so = one_class(c, c, True)
    pred = (len(c) == 1 and len(c[0][0]) == 1)
    if so:
        cnt += 1
    if so != pred:
        mism.append(show(c))
print('2. R10: constellations', len(sp10), 'self-orthogonal:', cnt, 'mismatches:', mism[:5])

# 3. R10: Phi orth EMPTY iff Phi one star
mism = [show(c) for c in sp10 if one_class(c, [], True) != (len(c) == 1)]
print('3. R10: Phi _|_ EMPTY iff one star; mismatches:', mism[:5])

# 4. R01: no regular guardian with prune(G) _|_ G
g01 = guardians(['p', 'q'], [X_, a], [True, False], 2, 2)
bad = [show(G) for G in g01 if is_regular_guardian(G) and anchored(prune(G), G, False)]
print('4. R01: regular guardians', len(g01), 'self-orthogonal:', bad[:5])

# 5. R11: prune(G) _|_ G iff G is a single wire
g11 = guardians(['p', 'q'], [X_, a, b, F(X_)], [True], 2, 2)
mism = []
cnt = 0
for G in g11:
    so = anchored(prune(G), G, True)
    pred = (len(G) == 1 and len(G[0][0]) == 1)
    if so:
        cnt += 1
    if so != pred:
        mism.append(show(G))
print('5. R11: regular guardians', len(g11), 'self-orthogonal:', cnt, 'mismatches:', mism[:5])

# 6. R11 guardian-level duality: compute G^perp for wire families within the space
def gg(G, J, role=True):
    return anchored(prune(G), J, role) and anchored(prune(J), G, role)

def perp(fam, space):
    return [J for J in space if all(gg(G, J) for G in fam)]

def key(G):
    return show(G)

for sites in (['p'], ['p', 'q']):
    space = guardians(sites, [X_, a, b, F(X_), F(a)], [True], 2, 2)
    wires = lambda T: [[([(True, 'p', t)], True)] for t in T]
    for name, T in [('{X,a}', [X_, a]), ('{X}', [X_]), ('{X,a,b}', [X_, a, b]),
                    ('{X,f(X),f(a)}', [X_, F(X_), F(a)])]:
        fam = wires(T)
        P = perp(fam, space)
        Ps = sorted(key(G) for G in P)
        Fs = sorted(key(G) for G in fam)
        print('6. R11 L=%s T=%s: |space|=%d perp=%s selfdual=%s' %
              (sites, name, len(space), Ps, Ps == Fs))
