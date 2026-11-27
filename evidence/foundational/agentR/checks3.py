"""Check 7c/7d: petiole + up to 3 one-ray stars, both separation directions, R11 and R01."""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from regimes import *
x, y, z, U = V('x'), V('y'), V('z'), V('U')
l, r = C('l'), C('r')
msign = {0: True, 1: False, 2: True, 3: False}
Ld = [([(True, 0, x), (False, 1, x), (True, 2, y), (False, 3, y)], False)]
Nd = [([(True, 0, x), (False, 1, x), (True, 2, y), (False, 3, z)], False)]

def star_options(signs_of, maxrays):
    per_leaf = []
    for leaf in range(4):
        choices = [None]
        for s in signs_of(leaf):
            for t in (U, l, r):
                choices.append((s, leaf, t))
        per_leaf.append(choices)
    out = []
    for combo in itertools.product(*per_leaf):
        rays = [c for c in combo if c is not None]
        if 1 <= len(rays) <= maxrays:
            out.append(rays)
    return out

for role, label, signs_of, pmax in (
        (True, 'R11', lambda k: [not msign[k]], 4),
        (False, 'R01', lambda k: [True, False], 2)):
    pets = star_options(signs_of, pmax)
    ones = [[(s, leaf, t)] for leaf in range(4) for s in signs_of(leaf) for t in (U, l, r)]
    cnt = sepL = sepN = 0
    exN = None
    for pet in pets:
        for k in range(0, 4):
            for combo in itertools.combinations(range(len(ones)), k):
                G = [(pet, True)] + [(ones[i], False) for i in combo]
                cnt += 1
                pL = anchored(Ld, G, role)
                pN = anchored(Nd, G, role)
                if pL and not pN:
                    sepL += 1
                if pN and not pL:
                    sepN += 1
                    exN = exN or show(G)
    print('%s petiole(<=%d rays) + <=3 one-ray stars: guardians %d; L-passes-N-fails %d; N-passes-L-fails %d, e.g. %s'
          % (label, pmax, cnt, sepL, sepN, exN))
