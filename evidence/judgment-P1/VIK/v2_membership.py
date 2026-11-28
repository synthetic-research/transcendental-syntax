"""v2: A1 (membership <=> exhaustiveness) on VIK's cover counter, which is exact on the sequent
tests (they are acyclic).  Witnesses for non-exhaustive arrows are found by the exact window."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import random
import time
from vikx import *
from vikgen import *

t0 = time.time()
rng = random.Random(58)
N2 = Prod(NAT, NAT)
pairs = [(NAT, TWO), (TWO, NAT), (NAT, NAT), (Sum(ONE, NAT), NAT), (NAT, Sum(ONE, NAT)),
         (Prod(NAT, TWO), Sum(NAT, NAT)), (Sum(NAT, NAT), NAT), (NAT, N2), (N2, NAT), (NAT, Prod(NAT, TWO)),
         (THREE, NAT), (N2, N2), (Prod(Sum(NAT, NAT), NAT), NAT), (Prod(NAT, N2), NAT)]
tot = {'exh': 0, 'exh_pass_all': 0, 'nonexh': 0, 'witness_fail': 0, 'nonexh_pass_all_bounded': 0,
       'tests': 0, 'inexact': 0, 'disagree_with_A1': 0}
for A, B in pairs:
    TY = {'i': A, 'o': B}
    tests = seq_tests(A, B, rng, nrand_pts=3, nrand_splits=3, d=2)
    for trial in range(6):
        f = random_arrow(A, B, rng, steps=rng.randint(0, 4), nat_depth=2)
        assert exhaustive(f, A) and disjoint(f) and determinate(f)
        tot['exh'] += 1
        allp = True
        for T in tests:
            v = verdict_cover(arrow(f), T, TY, K=2)
            tot['tests'] += 1
            if v == 'pass?':
                tot['inexact'] += 1
            if v != 'pass':
                allp = False
        tot['exh_pass_all'] += allp
        # non-exhaustive variants: drop one star (if >= 2), or narrow one guard
        variants = []
        if len(f) >= 2:
            k = rng.randrange(len(f))
            variants.append(f[:k] + f[k + 1:])
        k = rng.randrange(len(f))
        g, t = f[k]
        vs = list(vars_sorted(g).items())
        if vs:
            n, sv = rng.choice(vs)
            ims = expand_var(g, n, sv, Fresh('nn'), 2)
            _, im = ims[0]
            variants.append(f[:k] + [(subst(g, {n: im}), subst(t, {n: im}))] + f[k + 1:])
        for h in variants:
            ok, c = covers([gg for gg, _ in h], A)
            if ok:
                continue
            tot['nonexh'] += 1
            w = point(c) + []
            v = verdict_cover(arrow(h), w, TY)
            tot['witness_fail'] += (v == 'fail')
            allp = True
            for T in tests:
                v = verdict_cover(arrow(h), T, TY, K=2)
                tot['tests'] += 1
                if v == 'pass?':
                    tot['inexact'] += 1
                if v != 'pass':
                    allp = False
            tot['nonexh_pass_all_bounded'] += allp
for k, v in tot.items():
    print('%-28s %d' % (k, v))
print('time %.1fs' % (time.time() - t0))
