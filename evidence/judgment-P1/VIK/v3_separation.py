"""v3: Result S (f ~c g iff f-bar = g-bar) on VIK's executor.
(A) same-function pairs (eta-refinements, at every depth and on non-N variables) against random
    typed interface tests, cyclic ones included (two-ray stars, test splits with two-ray
    alternatives, blank stars): separations among exactly decided verdicts.
(B) different-function pairs: the probe at the first differing closed argument separates.
(C) cyclic tests at {i:N, o:N}: VIK's exact oracle against the cover counter, for same-function
    pairs, including the T_fix family."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import random
import time
from vikx import *
from vikgen import *
from vikorac import oracle_verdict

t0 = time.time()
rng = random.Random(3211)
N2 = Prod(NAT, NAT)
pairs = [(NAT, NAT), (NAT, TWO), (TWO, NAT), (Sum(ONE, NAT), NAT), (Prod(NAT, TWO), Sum(NAT, NAT)),
         (NAT, N2), (N2, NAT), (Sum(NAT, NAT), Prod(NAT, TWO))]


def random_test_split(A, B, rng, nalt=None, blank=True):
    """a test split at o whose alternatives are two-ray stars [+o(q), -i(p)] (cyclic against any
    arrow), with pairwise non-unifiable guards q, plus an optional blank star."""
    fr = Fresh('s')
    qs = random_split(B, rng, steps=rng.randint(1, 3), nat_depth=2)
    if nalt is None:
        nalt = rng.randint(1, len(qs))
    qs = rng.sample(qs, min(nalt, len(qs)))
    T = []
    for q in qs:
        pool = pool_of(q)
        pool.setdefault(NAT, []).append(fr(NAT))
        pool.setdefault(A, []).append(fr(A))
        p = random_term(A, pool, rng, depth=2, pvar=0.5)
        T.append(((+1, 'o', q), (-1, 'i', p)))
    if blank:
        T.append(tuple())
    return T


# ------------------------------------------------------------------ (A)
stA = {'pairs': 0, 'tests': 0, 'both_exact': 0, 'separated': 0, 'inexact': 0, 'passes': 0, 'cyclic_exact': 0}
for A, B in pairs:
    TY = {'i': A, 'o': B}
    for trial in range(8):
        f = random_arrow(A, B, rng, steps=rng.randint(0, 3), nat_depth=2)
        g = eta_refine(f, rng, steps=rng.randint(1, 4), nat_depth=3)
        assert same_function_window(f, g, A, 6)
        stA['pairs'] += 1
        tests = [random_test(A, B, rng, max_stars=3, p_cyclic=0.4) for _ in range(25)]
        tests += [random_test_split(A, B, rng) for _ in range(15)]
        for T in tests:
            a = verdict_cover(arrow(f), T, TY, K=3)
            b = verdict_cover(arrow(g), T, TY, K=3)
            stA['tests'] += 1
            if a in ('pass', 'fail') and b in ('pass', 'fail'):
                stA['both_exact'] += 1
                stA['separated'] += (a != b)
                stA['passes'] += (a == 'pass')
                ok, why, sk = analyse(arrow(f), T, TY)
                if ok and len(sk.edges) >= len(sk.verts):
                    stA['cyclic_exact'] += 1
            else:
                stA['inexact'] += 1
                if (a == 'fail' and b == 'pass?') or (a == 'pass?' and b == 'fail'):
                    # a 'fail' found by a correct cover against an inexact pass: a real separation?
                    stA['separated'] += 1
print('(A) same-function pairs:', stA)

# ------------------------------------------------------------------ (B)
stB = {'pairs': 0, 'probe_separates': 0}
for A, B in pairs:
    TY = {'i': A, 'o': B}
    for trial in range(8):
        f = random_arrow(A, B, rng, steps=rng.randint(0, 3))
        g = random_arrow(A, B, rng, steps=rng.randint(0, 3))
        diff = [c for c in values(A, 6) if fun(f, c) != fun(g, c)]
        if not diff:
            continue
        c = diff[0]
        stB['pairs'] += 1
        T = point(c) + [((+1, 'o', fun(f, c)),)]
        a = verdict_cover(arrow(f), T, TY)
        b = verdict_cover(arrow(g), T, TY)
        stB['probe_separates'] += (a == 'pass' and b == 'fail')
print('(B) different-function pairs:', stB)

# ------------------------------------------------------------------ (C)
stC = {'pairs': 0, 'tests': 0, 'oracle_pass': 0, 'oracle_fail': 0, 'cover_contradicts_oracle': 0,
       'cover_inexact_on_oracle_pass': 0, 'cover_inexact_on_oracle_fail': 0, 'oracle_separates_pair': 0}
TY = {'i': NAT, 'o': NAT}
fr = Fresh('c')
for trial in range(60):
    f = random_arrow(NAT, NAT, rng, steps=rng.randint(0, 2), nat_depth=3, out_depth=3)
    g = eta_refine(f, rng, steps=rng.randint(1, 3), nat_depth=2)
    stC['pairs'] += 1
    for _ in range(12):
        u = fr(NAT)
        p = rng.choice([u, S(u), S(u, 2), num(rng.randint(0, 3)), S(fr(NAT), rng.randint(0, 2))])
        q = rng.choice([u, S(u), S(u, 2), num(rng.randint(0, 3)), S(fr(NAT), rng.randint(0, 2))])
        kb = rng.choice([0, 1, 1, 1, 2])
        T = [((-1, 'i', p), (+1, 'o', q))] + [tuple()] * kb
        of, og = oracle_verdict(f, p, q, kb), oracle_verdict(g, p, q, kb)
        stC['tests'] += 1
        stC['oracle_separates_pair'] += (of != og)
        stC['oracle_pass' if of == 'pass' else 'oracle_fail'] += 1
        for h, o in ((f, of), (g, og)):
            v = verdict_cover(arrow(h), T, TY, K=3)
            if v == 'pass?':
                stC['cover_inexact_on_oracle_pass' if o == 'pass' else 'cover_inexact_on_oracle_fail'] += 1
            elif v != o:
                stC['cover_contradicts_oracle'] += 1
print('(C) cyclic two-ray tests at {i:N, o:N}:', stC)
print('time %.1fs' % (time.time() - t0))
