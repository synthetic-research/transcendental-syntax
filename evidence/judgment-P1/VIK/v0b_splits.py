"""v0b: cover counter (covering lemma) against brute-force diagrams on cyclic tests whose cyclic
vertex is a test SPLIT with two-ray alternatives [+o(q), -i(p)] (the shape of T_M in v4), plus
blank stars, at types with N."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import random
import time
from vikx import *
from vikgen import *

t0 = time.time()
rng = random.Random(5)
types = [(NAT, NAT), (Sum(ONE, NAT), Sum(ONE, NAT)), (NAT, TWO), (Prod(TWO, NAT), Prod(TWO, NAT)), (TWO, TWO)]
stats = {}
for trial in range(700):
    A, B = rng.choice(types)
    f = random_arrow(A, B, rng, steps=rng.randint(0, 2), nat_depth=2)
    fr = Fresh('s')
    qs = random_split(B, rng, steps=rng.randint(0, 2), nat_depth=2)
    qs = rng.sample(qs, rng.randint(1, len(qs)))
    T = []
    for q in qs:
        pool = pool_of(q)
        pool.setdefault(NAT, []).append(fr(NAT))
        pool.setdefault(A, []).append(fr(A))
        T.append(((+1, 'o', q), (-1, 'i', random_term(A, pool, rng, depth=2, pvar=0.6))))
    T += [tuple()] * rng.choice([0, 1, 1, 2])
    TY = {'i': A, 'o': B}
    a = verdict_cover(arrow(f), T, TY, K=3)
    try:
        b = verdict_brute(arrow(f), T, TY, VB=9)
    except RuntimeError:
        b = 'budget'
    stats[(a, b)] = stats.get((a, b), 0) + 1
for k in sorted(stats):
    print('  cover=%-6s brute=%-7s : %d' % (k[0], k[1], stats[k]))
bad = sum(v for (a, b), v in stats.items() if (a in ('pass', 'fail') and b in ('pass', 'fail') and a != b)
          or (a == 'pass?' and b == 'fail') or (a == 'fail' and b == 'pass'))
print('  contradictions between exact verdicts: %d' % bad)
print('time %.1fs' % (time.time() - t0))
