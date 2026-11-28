"""v9: (TS-H4) in the generality TS uses, with my executor.
(A) member of S  <=>  exhaustive, for admissible arrows between E, BxB and pullback objects P_sigma,
    against ALL typed points of the domain (closed, partial, correlated, generic) and consumers
    (none, eps, total single consumers, exhaustive splits incl. non-linear); and the empty arrow.
(B) a bounded, independent check of the co-point classification (TFa's G2'): every typed test at
    {o} built from small stars, passed by every typed point, is empty, a total single consumer, or
    an exhaustive disjoint split; and conversely."""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vts import *  # noqa: F401,F403
from v3_lib import rand_arrow  # noqa: E402

t0 = time.time()
rng = random.Random(9090)
p = p_family()
Pkp = pullback(p, p_family())['P']                       # ((1+1)x(1+1)) + (1x1)
Ppi = pullback(arrow(BB, B, [(pair(var(B, 'x'), var(B, 'y')), var(B, 'x'))]), p)['P']
x = var(B, 'x')
yv = var(B, 'y')
Ppi = pullback(arrow(BB, B, [(pair(x, yv), x)]), p)['P']
PAIRS = [(E, B), (BB, B), (B, E), (E, E), (BB, BB), (Pkp, E), (E, Pkp), (Ppi, BB), (BB, Ppi)]
print('(A) member of S <=> exhaustive; points: all typed points of the domain (capped at 60)')
tot = dict(arrows=0, exh=0, mismatch=0, tests=0, overflow=0, empty_pt_pass=0, empty_eps_fail=0, nonexh_pt_fail=0)
for dom, cod in PAIRS:
    pts = all_points(dom)
    if len(pts) > 60:
        pts = pts[:20] + rng.sample(pts[20:], 40)
    for k in range(10):
        f = rand_arrow(rng, dom, cod)
        cands = [f]
        if len(f[2]) >= 2:
            alts = list(f[2])
            alts.pop(rng.randrange(len(alts)))
            cands.append(arrow(dom, cod, alts))              # non-exhaustive
        for A in cands:
            ok, n, ov, first = member_S(A, pts=pts)
            tot['arrows'] += 1
            tot['tests'] += n
            tot['overflow'] += ov
            ex = exhaustive(A)
            tot['exh'] += ex
            tot['mismatch'] += (ok == n) != ex
            if not ex:
                c = next(c for c in closed(dom) if ev(A, c) is None)
                tot['nonexh_pt_fail'] += not verdict(stars_of(A), [[(-1, 'i', c)]], TYof(A))[0]
    # the empty arrow
    Z = arrow(dom, cod, [])
    c = closed(dom)[0]
    tot['empty_pt_pass'] += verdict([], [[(-1, 'i', c)]], TYof(Z))[0]
    tot['empty_eps_fail'] += not verdict([], [[(-1, 'i', c)], [(+1, 'o', var(cod, 'w'))]], TYof(Z))[0]
    print('   %s -> %s done' % (sstr(dom), sstr(cod)))
print('  ', tot)

print('(B) co-points at {o}, bounded enumeration')


def payload_pool(s):
    pool = all_points(s)
    return pool[:14] if len(pool) > 14 else pool


def candidate_tests(s, rng, n):
    pool = payload_pool(s)
    out = []
    for _ in range(n):
        T = []
        for _ in range(rng.choice([0, 1, 1, 2, 2, 3, 3, 4])):
            r = rng.random()
            if r < 0.12:
                T.append([])                                   # blank star
            elif r < 0.85:
                T.append([(+1, 'o', rng.choice(pool))])        # consumer
            elif r < 0.93:
                T.append([(-1, 'o', rng.choice(pool))])        # a - ray
            else:
                T.append([(+1, 'o', rng.choice(pool)), (+1, 'o', rng.choice(pool))])
        out.append(fresh_copy(T))
    # add the predicted co-points explicitly
    out.append([])
    out.append([[(+1, 'o', var(s, 'w'))]])
    for fam in exhaustive_splits(s, 20):
        out.append(fresh_copy([[(+1, 'o', g)] for g in fam]))
    return out


def predicted(T, s):
    if any(len(st) != 1 or st[0][0] != +1 for st in T):
        return len(T) == 0
    gs = [st[0][2] for st in T]
    if len(gs) == 0:
        return True
    if any(unifiable(g1, g2) for g1, g2 in itertools.combinations(gs, 2)):
        return False
    return all(any(match(g, c) is not None for g in gs) for c in closed(s))


for s in [B, E, BB, SUM(ONE, B)]:
    pts = all_points(s) + closed(s)
    res = dict(tests=0, copoints=0, mismatch=0, overflow=0)
    for T in candidate_tests(s, rng, 400):
        res['tests'] += 1
        allpass = True
        ovf = False
        for t in pts:
            v, info = verdict([[(-1, 'o', t)]], T, {'o': s})
            ovf |= bool(info.get('overflow'))
            if not v:
                allpass = False
                break
        res['overflow'] += ovf
        res['copoints'] += allpass
        if allpass != predicted(T, s) and not ovf:
            res['mismatch'] += 1
            print('     MISMATCH at %s: %s (all points pass: %s)' % (sstr(s), cstr(T), allpass))
    print('   %-12s %s' % (sstr(s), res))
print('v9 done in %.1fs' % (time.time() - t0))
