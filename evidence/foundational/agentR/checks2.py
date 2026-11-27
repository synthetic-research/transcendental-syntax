"""Checks 7-8: separation of L and N under the anchored regimes (limited guardian spaces)."""
import sys
import os
import itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from regimes import *

x, y, z, U = V('x'), V('y'), V('z'), V('U')
l, r = C('l'), C('r')
msign = {0: True, 1: False, 2: True, 3: False}
Ld = [([(True, 0, x), (False, 1, x), (True, 2, y), (False, 3, y)], False)]
Nd = [([(True, 0, x), (False, 1, x), (True, 2, y), (False, 3, z)], False)]

def star_options(role, maxrays):
    """Stars with at most one ray per leaf, at most maxrays rays."""
    opts = []
    per_leaf = []
    for leaf in range(4):
        choices = [None]
        signs = [not msign[leaf]] if role else [True, False]
        for s in signs:
            for t in (U, l, r):
                choices.append((s, leaf, t))
        per_leaf.append(choices)
    for combo in itertools.product(*per_leaf):
        rays = [c for c in combo if c is not None]
        if 1 <= len(rays) <= maxrays:
            opts.append(rays)
    return opts

def run(role, pet_max, other_max, label):
    pets = star_options(role, pet_max)
    others = [None] + star_options(role, other_max)
    sepL = sepN = total = 0
    exL = exN = None
    for pet in pets:
        for o in others:
            G = [(pet, True)] + ([] if o is None else [(o, False)])
            total += 1
            pL = anchored(Ld, G, role)
            pN = anchored(Nd, G, role)
            if pL and not pN:
                sepL += 1
                exL = exL or show(G)
            if pN and not pL:
                sepN += 1
                exN = exN or show(G)
    print('%s: guardians %d; L passes & N fails: %d %s; N passes & L fails: %d %s'
          % (label, total, sepL, exL, sepN, exN))

run(True, 4, 4, '7a. R11 (petiole <=4 rays, + <=1 star <=4 rays)')
run(False, 3, 2, '7b. R01 (petiole <=3 rays, + <=1 star <=2 rays, both signs)')

# 7c. R11 with petiole + up to 3 one-ray stars (colour-like), payloads U,l,r
role = True
pets = star_options(True, 4)
ones = [[(not msign[leaf], leaf, t)] for leaf in range(4) for t in (U, l, r)]
cnt = sep = 0
for pet in pets:
    for k in range(0, 4):
        for combo in itertools.combinations(range(len(ones)), k):
            G = [(pet, True)] + [(ones[i], False) for i in combo]
            cnt += 1
            if anchored(Ld, G, True) and not anchored(Nd, G, True):
                sep += 1
print('7c. R11 petiole + <=3 one-ray stars: guardians %d; L passes & N fails: %d' % (cnt, sep))

# 8. Controls R01 deg and R11 deg: isolated anchor star allowed (Def 3 dropped)
for role, label in ((True, 'R11deg'), (False, 'R01deg')):
    G = [([], True)] + [([(not msign[k] if True else None, k, l if k < 3 else r)], False)
                        for k in range(4)]
    print('8. %s colour test %s: L passes %s, N passes %s'
          % (label, show(G), anchored(Ld, G, role), anchored(Nd, G, role)))
