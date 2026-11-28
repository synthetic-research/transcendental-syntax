import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx
from vxlib import R, pad

def pool_constellations(B, max2=True):
    ts = vx.terms(B, depth=2)
    rays = [R(s, 'q', vx.rename_vars(t, 'E')) for t in ts for s in (1, -1)]
    stars1 = [(r,) for r in rays]
    stars2 = [(a, b) for a, b in itertools.combinations(rays, 2)]
    pool_small = stars1 + [(), (pad(),)]
    pool = pool_small + stars2
    out = [[]]
    for s in pool:
        out.append([s])
    for a, b in itertools.combinations_with_replacement(range(len(pool)), 2):
        out.append([pool[a], pool[b]])
    for c in itertools.combinations_with_replacement(range(len(pool_small)), 3):
        out.append([pool_small[i] for i in c])
    return out


